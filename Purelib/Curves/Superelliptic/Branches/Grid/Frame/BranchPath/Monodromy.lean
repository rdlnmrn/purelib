module

public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.BranchPath
public import Purelib.Data.Fin.Bijection.Iteration
public import Purelib.RootIsolation.Power.Grid.EdgeBank.Cell
public import Purelib.Riemann.Paths.PreparedPathWinding
import Purelib.Curves.Superelliptic.Branches.Grid.Classification
import Purelib.Polynomial.Geometry.Grid.CellBoundary
import Purelib.Polynomial.Geometry.Grid.Winding
import Purelib.RootIsolation.Power.Grid.EdgeBank.Walk.BasedWinding
import Purelib.RootIsolation.Power.Grid.EdgeBank.Walk.Iteration
import Purelib.Tactic.Ring

/-! # The branch and exterior monodromies at the same retained frame corner -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed

open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Data
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.Grid
open Purelib.Riemann.Paths.PreparedPathWinding
open Purelib.RootIsolation.Power.Grid

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {framed : Framed original} {branch : Fin curve.polynomial.natDegree}

/-- The positive enclosing boundary on the same grid, starting at the lower-right frame corner.

The four original subdivided lines are cyclically reordered around the
specified corner. Each line keeps its direction and grid intervals.
-/
@[expose] public def exteriorAtBottomRight (framed : Framed original) :
    Walks.Walk framed.bank.grid (point framed.bank.ambient.xUpper framed.bank.ambient.yLower)
      (point framed.bank.ambient.xUpper framed.bank.ambient.yLower) :=
  let bank := framed.bank
  let frame := framed.frame
  let axes := frame.axes
  let bottom := axes.horizontal bank.ambient.yLower frame.yLower
  let right := axes.vertical bank.ambient.xUpper frame.xUpper
  let top := axes.horizontal bank.ambient.yUpper frame.yUpper
  let left := axes.vertical bank.ambient.xLower frame.xLower
  (right.append (top.reverse.append left.reverse)).append bottom

/-- Cyclically changing the start of the original frame boundary preserves its exact winding. -/
public theorem exteriorAtBottomRight_winding (framed : Framed original) :
    ClearPath.rawWinding framed.exteriorAtBottomRight.path = (4 : Int) * curve.polynomial.natDegree := by
  let bank := framed.bank
  let frame := framed.frame
  let axes := frame.axes
  let bottom := axes.horizontal bank.ambient.yLower frame.yLower
  let rest := (axes.vertical bank.ambient.xUpper frame.xUpper).append
    ((axes.horizontal bank.ambient.yUpper frame.yUpper).reverse.append
      (axes.vertical bank.ambient.xLower frame.xLower).reverse)
  exact (Winding.Walk.append_winding rest bottom).trans
    ((Int.add_comm _ _).trans ((Winding.Walk.append_winding bottom rest).symm.trans framed.exterior_winding))

/-- The actual bottom walk transports the positive exterior action between the two original starts.

The lower-left and lower-right walks use the same bottom segment and the
same ordered remainder. Their actions retain the same grid edge bank and
all original sheet labels.
-/
public theorem exteriorAtBottomRight_along
    {frames : FrameBank framed.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    (edges : EdgeBank frames) (sheet : Fin sheets) :
    let bottom := framed.frame.axes.horizontal framed.bank.ambient.yLower framed.frame.yLower
    (edges.along framed.exteriorAtBottomRight).forward ((edges.along bottom).forward sheet) =
      (edges.along bottom).forward ((edges.along framed.exterior).forward sheet) := by
  let bank := framed.bank
  let frame := framed.frame
  let axes := frame.axes
  let bottom := axes.horizontal bank.ambient.yLower frame.yLower
  let rest := (axes.vertical bank.ambient.xUpper frame.xUpper).append
    ((axes.horizontal bank.ambient.yUpper frame.yUpper).reverse.append
      (axes.vertical bank.ambient.xLower frame.xLower).reverse)
  exact (edges.along_append rest bottom ((edges.along bottom).forward sheet)).trans
    (congrArg (edges.along bottom).forward (edges.along_append bottom rest sheet).symm)

namespace BranchFramePath

/-- The selected branch cell's positive boundary, based at the same actual lower-right frame corner.

Follow the retained two signed branch walks, take the four original cell
boundary sides, and return along the inverse of the same branch walks.
-/
@[expose] public def basedBoundary (path : framed.BranchFramePath branch) :
    Walks.Walk framed.bank.grid (point framed.bank.ambient.xUpper framed.bank.ambient.yLower)
      (point framed.bank.ambient.xUpper framed.bank.ambient.yLower) :=
  let connector := path.1.append path.2
  let boundary := CellBoundary.Cell.boundaryWalk (framed.bank.cell branch) (framed.bank.cell_mem branch)
  connector.append (boundary.append connector.reverse)

/-- The based branch boundary has raw winding four on the original grid. -/
public theorem basedBoundary_winding (path : framed.BranchFramePath branch) :
    ClearPath.rawWinding path.basedBoundary.path = 4 := by
  let connector := path.1.append path.2
  let cell := framed.bank.cell branch
  let member := framed.bank.cell_mem branch
  let boundary := CellBoundary.Cell.boundaryWalk cell member
  have selected : ClearPath.rawWinding boundary.path = 4 :=
    (CellBoundary.Cell.boundaryWalk_winding cell member).trans (framed.bank.selected_winding_four branch)
  exact (Winding.Walk.append_winding connector (boundary.append connector.reverse)).trans
    ((congrArg (ClearPath.rawWinding connector.path + ·)
      ((Winding.Walk.append_winding boundary connector.reverse).trans
        (congrArg₂ (fun a b : Int => a + b) selected (Winding.Walk.reverse_winding connector)))).trans
      (by ring1))

/-- The actual signed branch boundary has an edge, since the empty walk has zero winding. -/
private theorem basedBoundary_positive (path : framed.BranchFramePath branch) : 0 < path.basedBoundary.edgeCount := by
  have winding := path.basedBoundary_winding
  generalize path.basedBoundary = walk at winding ⊢
  cases walk with
  | nil => exact False.elim ((by decide : (0 : Int) ≠ 4) winding)
  | cons edge tail => exact Nat.succ_pos _

/-- Read the based branch action using the original branch anchor transport and cell matching.

The forward transport reaches the existing cell anchor frame. The saved
counterclockwise cell boundary acts at that frame, and the inverse of the
same transport returns to the original lower-right frame.
-/
public theorem basedBoundary_forward
    {frames : FrameBank framed.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    (edges : EdgeBank frames) (path : framed.BranchFramePath branch) (sheet : Fin sheets) :
    (edges.along path.basedBoundary).forward sheet =
      (path.matching edges).backward
        ((edges.boundary (framed.bank.cell branch) (framed.bank.cell_mem branch)).forward
          ((path.matching edges).forward sheet)) := by
  let connector := path.1.append path.2
  let cell := framed.bank.cell branch
  let member := framed.bank.cell_mem branch
  let boundary := CellBoundary.Cell.boundaryWalk cell member
  let moved := (edges.along connector).forward sheet
  rw [matching_eq]
  exact (edges.along_append connector (boundary.append connector.reverse) sheet).trans
    ((edges.along_append boundary connector.reverse moved).trans
      ((edges.along_reverse connector ((edges.along boundary).forward moved)).trans
        (congrArg (edges.along connector).backward (edges.boundary_along cell member moved))))

/-- Inverting the based branch action reads the same cell matching in reverse. -/
public theorem basedBoundary_backward
    {frames : FrameBank framed.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    (edges : EdgeBank frames) (path : framed.BranchFramePath branch) (sheet : Fin sheets) :
    (edges.along path.basedBoundary).backward sheet =
      (path.matching edges).backward
        ((edges.boundary (framed.bank.cell branch) (framed.bank.cell_mem branch)).backward
          ((path.matching edges).forward sheet)) := by
  let based := edges.along path.basedBoundary
  let connector := path.matching edges
  let boundary := edges.boundary (framed.bank.cell branch) (framed.bank.cell_mem branch)
  let middle := boundary.backward (connector.forward sheet)
  let source := connector.backward middle
  have returned : based.forward source = sheet :=
    (path.basedBoundary_forward edges source).trans
      ((congrArg (fun label => connector.backward (boundary.forward label))
        (connector.forward_backward middle)).trans
        ((congrArg connector.backward (boundary.forward_backward (connector.forward sheet))).trans
          (connector.backward_forward sheet)))
  exact (congrArg based.backward returned).symm.trans (based.backward_forward source)

/-- The actual based boundaries of two original branch cells act identically on the same frame sheet. -/
public theorem basedBoundary_forward_eq {other : Fin curve.polynomial.natDegree}
    {frames : FrameBank framed.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    (edges : EdgeBank frames) (path : framed.BranchFramePath branch) (second : framed.BranchFramePath other)
    (sheet : Fin sheets) :
    (edges.along path.basedBoundary).forward sheet = (edges.along second.basedBoundary).forward sheet :=
  edges.along_winding_eq path.basedBoundary path.basedBoundary second.basedBoundary path.basedBoundary_positive
    path.basedBoundary_winding (path.basedBoundary_winding.trans second.basedBoundary_winding.symm) sheet

/-- The actual exterior acts as the degree power of the transported finite branch action.

Both sides start at the same retained lower-right frame and use the same
original sheet labels. The branch side retains the chosen original branch
cell and both signed frame walks.
-/
public theorem exteriorAtBottomRight_forward
    {frames : FrameBank framed.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    (edges : EdgeBank frames) (path : framed.BranchFramePath branch) (sheet : Fin sheets) :
    (edges.along framed.exteriorAtBottomRight).forward sheet =
      Fin.Bijection.iterateForward (edges.along path.basedBoundary) curve.polynomial.natDegree sheet := by
  let loop := path.basedBoundary
  let steps := curve.polynomial.natDegree
  have repeated : ClearPath.rawWinding (loop.repeat steps).path = (4 : Int) * steps :=
    (Winding.Walk.repeat_winding loop steps).trans
      ((congrArg (fun raw => (steps : Int) * raw) path.basedBoundary_winding).trans (by ring1))
  exact (edges.along_winding_eq loop framed.exteriorAtBottomRight (loop.repeat steps)
    path.basedBoundary_positive path.basedBoundary_winding
      (framed.exteriorAtBottomRight_winding.trans repeated.symm) sheet).trans
    (edges.along_repeat loop steps sheet)

end BranchFramePath

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed
