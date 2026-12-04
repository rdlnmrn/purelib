module

import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.List.Fold
public import Purelib.Integration.Polynomial.Gaussian.Cell.Basic
meta import Purelib.Elab.ConstructiveInjectivity

section
@[expose] public section

/-!
# Progressive finite integration with Gaussian coefficients

This is the period-facing integration kernel.  Every model is still a finite
list of rationally parameterized cells, but its local polynomial coefficients
are Gaussian rationals.  Hence a cell can approximate a genuinely complex
coefficient before multiplication by the complex path displacement.
-/

namespace Purelib.Integration.Polynomial.Gaussian.Path.Basic

open Purelib.Integration.Polynomial.Gaussian.Cell in
set_option genInjectivity false in
/-- An ordered finite list of original Gaussian polynomial integration cells.

The carrier retains each cell's endpoints, polynomial, allowance and observations without imposing a separate
endpoint-joining condition. -/
structure PathModel where
  /-- The retained ordered original Gaussian polynomial cells. -/ cells : List Basic.CellModel

constructive_injectivity PathModel

namespace PathModel

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Data.List

open Purelib.Data.Gaussian in
open Purelib.Integration.Polynomial in
/-- Sum the original cell integral samples in retained list order.

The reversed original cells supply the right-to-left traversal. Each sample
is added on the left of the same accumulated tail sum, retaining the original
right-fold association without materializing an array.
-/
def integralSample (path :
  PathModel) : Basic.Canonical :=
  path.cells.reverse.foldl (fun total cell => cell.integralSample + total) 0

/-- Read the original retained-cell right fold from its order-preserving execution. -/
theorem integralSample_eq_foldr (path : PathModel) :
    path.integralSample = path.cells.foldr (fun cell total => cell.integralSample + total) 0 :=
  Fold.foldl_reverse (fun (total : Canonical) (cell : CellModel) => cell.integralSample + total)
    0 path.cells

/-- A retained head contributes its original sample before the unchanged tail sum. -/
theorem integralSample_cons (cell : CellModel) (remaining : List CellModel) :
    (mk (cell :: remaining)).integralSample = cell.integralSample + (mk remaining).integralSample :=
  (integralSample_eq_foldr (mk (cell :: remaining))).trans
    (congrArg (cell.integralSample + ·) (integralSample_eq_foldr (mk remaining)).symm)

open Purelib.Data.Gaussian in
/-- The original ordered path integral is the Gaussian list sum of those SAME retained cell integral samples. -/
theorem integralSample_eq_gaussianSum (path : PathModel) :
    path.integralSample = Norm.Sum.Basic.gaussianSum
      (path.cells.map (fun cell => cell.integralSample)) := by
  have retained :
      path.cells.foldr (fun cell total => cell.integralSample + total) 0 =
        Norm.Sum.Basic.gaussianSum (path.cells.map (fun cell => cell.integralSample)) := by
    induction path.cells with
    | nil => rfl
    | cons head remaining inductionHypothesis =>
      change head.integralSample + remaining.foldr (fun cell total => cell.integralSample + total) 0 =
        head.integralSample + Norm.Sum.Basic.gaussianSum
          (remaining.map (fun cell => cell.integralSample))
      exact congrArg (head.integralSample + ·) inductionHypothesis
  exact (Fold.foldl_reverse (fun (total : Canonical) (cell : CellModel) => cell.integralSample + total)
    0 path.cells).trans retained

open Purelib.Data.Gaussian in
open Purelib.Integration.Polynomial in
open Purelib.Integration.Polynomial.Gaussian.Cell in
/-- A singleton Gaussian path has its original cell's exact integral sample. -/
@[simp] theorem singleton_integralSample (cell :
  Basic.CellModel) :
    (mk [cell]).integralSample = cell.integralSample := by
  exact (Fold.foldl_reverse (fun (total : Canonical) (entry : CellModel) => entry.integralSample + total)
    0 [cell]).trans (Basic.add_zero _)

open Purelib.Integration.Polynomial in
/-- Concatenate the exact two original ordered cell lists. -/
def concat (first second :
  PathModel) : PathModel :=
  ⟨first.cells ++ second.cells⟩

open Purelib.Data.Gaussian in
open Purelib.Data.List in
open Purelib.Integration.Polynomial in
/-- Concatenating Gaussian paths adds their original integral samples. -/
theorem integralSample_concat (first second :
  PathModel) :
    (first.concat second).integralSample =
      first.integralSample + second.integralSample := by
  have retained :
      (first.cells ++ second.cells).foldr (fun cell total => cell.integralSample + total) 0 =
        first.cells.foldr (fun cell total => cell.integralSample + total) 0 +
          second.cells.foldr (fun cell total => cell.integralSample + total) 0 := by
    rw [Fold.foldr_append]
    induction first.cells with
    | nil => exact (Basic.zero_add _).symm
    | cons cell remaining inductionHypothesis =>
      simp only [List.foldr_cons]
      rw [inductionHypothesis]
      exact (Basic.add_assoc _ _ _).symm
  have firstReading := Fold.foldl_reverse
    (fun (total : Canonical) (cell : CellModel) => cell.integralSample + total) 0 first.cells
  have secondReading := Fold.foldl_reverse
    (fun (total : Canonical) (cell : CellModel) => cell.integralSample + total) 0 second.cells
  exact (Fold.foldl_reverse (fun (total : Canonical) (cell : CellModel) => cell.integralSample + total)
    0 (first.cells ++ second.cells)).trans (retained.trans
      ((congrArg (fun value => value + second.cells.foldr (fun cell total => cell.integralSample + total) 0)
        firstReading.symm).trans (congrArg (first.integralSample + ·) secondReading.symm)))

open Purelib.Integration.Polynomial in
open Purelib.Integration.Polynomial.Gaussian.Cell in
/-- The path built from appended cell lists has the sum of the two original path samples. -/
@[simp] theorem integralSample_mk_append
    (first second : List Basic.CellModel) :
    (mk (first ++ second)).integralSample =
      (mk first).integralSample +
        (mk second).integralSample := by
  exact integralSample_concat (mk first)
    (mk second)

/-- Move the retained head cell to the end, preserving every original ordered cell occurrence. -/
def rotateHead (path : PathModel) : PathModel :=
  match path.cells with
  | [] => path
  | first :: remaining => ⟨remaining ++ [first]⟩

/-- A cyclic head rotation preserves the exact sum of the original finite cell samples. -/
theorem integralSample_rotateHead (path : PathModel) : path.rotateHead.integralSample = path.integralSample := by
  cases path with
  | mk cells =>
    cases cells with
    | nil => rfl
    | cons first remaining =>
      have retained : (mk (first :: remaining)).integralSample =
          first.integralSample + (mk remaining).integralSample :=
        (Fold.foldl_reverse (fun (total : Canonical) (cell : CellModel) => cell.integralSample + total)
          0 (first :: remaining)).trans
            (congrArg (first.integralSample + ·)
              (Fold.foldl_reverse (fun (total : Canonical) (cell : CellModel) => cell.integralSample + total)
                0 remaining).symm)
      change (mk (remaining ++ [first])).integralSample = (mk (first :: remaining)).integralSample
      rewrite [retained, integralSample_mk_append, singleton_integralSample]
      exact Canonical.add_comm _ _
end PathModel

end Purelib.Integration.Polynomial.Gaussian.Path.Basic

end
