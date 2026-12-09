module

public import Purelib.Curves.Superelliptic.Branches.Grid
public import Purelib.RootIsolation.Grid.Branch.Classification
public import Purelib.Polynomial.Clearance.Box.Region
import Purelib.RootIsolation.Winding.Clearance
import Purelib.Polynomial.Elimination.Axis.Separated
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.RootIsolation.State.WindingOne.Basic

/-!
# Exact branch winding of retained affine grid cells

The original complete branch inverse family places degree-many separated
winding-one states into its retained grid. The shared polynomial argument
proves winding four in each selected cell and zero in every other cell.
Selected cells reuse their actual four line certificates as ramified states.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.RootIsolation.Grid.Branch

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

/-- The actual refined winding-one state stored at an original branch's selected grid location. -/
@[expose] def state (bank : BranchGrid neighborhoods higher) (index : Fin curve.polynomial.natDegree) :
    State.WindingOne.Basic.WindingOneState curve.polynomial
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox curve.polynomial) := (bank.location index).state

/-- The same original state and cell banks form a degree-complete separated placement in their retained grid. -/
theorem placement (bank : BranchGrid neighborhoods higher) : Classification.Placement bank.grid bank.state bank.cell :=
  ⟨rfl, bank.cell_mem, bank.state_strict_cell, bank.cells_separated, bank.root_refines_ambient,
    fun index => (bank.cell_refines_source index).trans (neighborhoods.source higher index).refinesAmbient⟩

/-- Every cell outside the original selected branch family has exactly zero polynomial winding. -/
theorem unassigned_winding_zero (bank : BranchGrid neighborhoods higher)
    (cell : Geometry.Grid.ClearGrid.Cell curve.polynomial bank.ambient)
    (member : cell ∈ bank.grid.cells) (unassigned : ∀ index, cell ≠ bank.cell index) :
    Winding.Box.Basic.quadrupledBoxWinding curve.polynomial cell.box = 0 :=
  Classification.unassigned_winding_zero higher curve.squarefree
    (Elimination.Axis.Separated.separatedAxisEliminationCertificate curve.polynomial curve.nonzero
      (Nat.lt_trans (by decide : 0 < 1) higher)) bank.placement cell member unassigned

/-- Each original selected branch cell has winding exactly four in the retained normalization. -/
theorem selected_winding_four (bank : BranchGrid neighborhoods higher) (index : Fin curve.polynomial.natDegree) :
    Winding.Box.Basic.quadrupledBoxWinding curve.polynomial (bank.cell index).box = 4 :=
  Classification.selected_winding_four higher curve.squarefree
    (Elimination.Axis.Separated.separatedAxisEliminationCertificate curve.polynomial curve.nonzero
      (Nat.lt_trans (by decide : 0 < 1) higher)) bank.placement index

/-- Construct positive polynomial clearance throughout an original unassigned closed grid cell.

The original cell retains its box, ambient refinement and boundary
clearance. Its proved zero winding supplies a finite positive residual
target valid at every contained point, including the boundary. No root
selection, numerical success premise or supplied interior margin is needed.
-/
def ordinaryClearance (bank : BranchGrid neighborhoods higher)
    (cell : Geometry.Grid.ClearGrid.Cell curve.polynomial bank.ambient)
    (member : cell ∈ bank.grid.cells) (unassigned : ∀ index, cell ≠ bank.cell index) :
    Clearance.Box.Region.RegionClearance curve.polynomial cell.box :=
  Clearance.Box.Region.RegionClearance.ofZeroWinding higher curve.nonzero curve.squarefree
    ⟨cell.box, cell.box_refines, cell.box_proper, cell.boundaryClearance⟩
    (bank.unassigned_winding_zero cell member unassigned)

/-- Retain the actual selected cell as a winding-one state with its same original side-line clearance payloads. -/
@[expose] def ramifiedState (bank : BranchGrid neighborhoods higher) (index : Fin curve.polynomial.natDegree) :
    State.WindingOne.Basic.WindingOneState curve.polynomial
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox curve.polynomial) :=
  let cell := bank.cell index
  { box := cell.box
    refinesAmbient := (bank.cell_refines_source index).trans (neighborhoods.source higher index).refinesAmbient
    proper := cell.box_proper
    clearance := cell.boundaryClearance
    rawWindingFour := bank.selected_winding_four index
    ambientLeftClearance := cell.horizontal.lower.clearance.restrict bank.root_refines_ambient
    ambientRightClearance := cell.horizontal.upper.clearance.restrict bank.root_refines_ambient
    ambientBottomClearance := cell.vertical.lower.clearance.restrict bank.root_refines_ambient
    ambientTopClearance := cell.vertical.upper.clearance.restrict bank.root_refines_ambient }

/-- The actual selected state remains strictly enclosed by its same promoted ramified grid state. -/
theorem ramifiedState_owns (bank : BranchGrid neighborhoods higher) (index : Fin curve.polynomial.natDegree) :
    (bank.state index).box.StrictInterior (bank.ramifiedState index).box := bank.state_strict_cell index

/-- The promoted ramified grid state remains inside the same original branch inverse source. -/
theorem ramifiedState_refines_source (bank : BranchGrid neighborhoods higher) (index : Fin curve.polynomial.natDegree) :
    (bank.ramifiedState index).box.Refines (neighborhoods.source higher index).box := bank.cell_refines_source index

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
