module
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Geometry.ClearPath

import Purelib.Curves.Hyperelliptic.Branches.BranchCutLifts
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
public import Purelib.Polynomial.Geometry.Grid.FromStates
import Init.Data.List.OfFn
import Purelib.Data.List.OfFn.Basic
import Init.Prelude
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box


public section

/-!
# The common clear-line grid of the actual branch tours

The grid retains all four ambient line certificates of every selected branch
box.  Thus every original connector and branch-boundary corner lies on one
shared finite coordinate grid, and every branch box is covered.  These facts
do not classify the grid's interior faces or assert symplectic intersections.
-/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BranchGrid

open Purelib
open Purelib.Curves
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Branches.BranchCutLifts
open Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
open Purelib.Geometry
open Purelib.Polynomial.Geometry
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FromStates
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open _root_.Purelib.Polynomial.Geometry.Grid renaming ClearGrid -> Grid
open _root_.Purelib.Polynomial.Geometry.Grid.ClearGrid (VerticalLine HorizontalLine)
open _root_.Purelib.Polynomial.Geometry.Grid.ClearGrid (build build_vertical_coordinates build_horizontal_coordinates)
open _root_.Purelib.Polynomial.Geometry.Grid.ClearGridCoverage (Located)
open Purelib.Polynomial.Geometry.Grid.FromStates (BranchState verticalSides horizontalSides)

open _root_.Purelib.Polynomial.Geometry.Grid renaming ClearGrid -> Grid

/-- The original shrinking states, materialized once for the finite branch family. Both period tours and this grid use
the same refinement index. -/
@[expose] def branchStates {genus : Nat} (curve : HyperellipticCurve genus) (branches :
  BranchIsolation.Data curve)
    (higher : 1 < curve.polynomial.natDegree) (refinement : Nat) : List (BranchState curve.polynomial
      (Cuts.Ambient curve)) :=
  List.ofFn fun index => Cuts.refinedState branches higher index refinement

/-- Every original branch occurrence contributes its exact refined state to the shared finite state list. -/
theorem refinedState_mem_branchStates {genus : Nat} (curve : HyperellipticCurve genus) (branches :
  BranchIsolation.Data curve)
    (higher : 1 < curve.polynomial.natDegree) (refinement : Nat) (index : Data.Index branches) :
    Cuts.refinedState branches higher index refinement ∈
      branchStates curve branches higher refinement :=
  Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩

/-- Construct one clear-line grid from the original branch states at their shared refinement index. -/
@[expose] def branchGrid {genus : Nat} (curve : HyperellipticCurve genus) (branches :
  BranchIsolation.Data curve)
    (higher : 1 < curve.polynomial.natDegree) (refinement : Nat) : ClearGrid curve.polynomial
      (Cuts.Ambient curve)
      :=
  FromStates.ofStates (branchStates curve
    branches higher refinement)

/-- Both bends and endpoints of every standard connector are in this one grid, independently of which branch indices are
paired. -/
theorem branchGrid_connector {genus : Nat} (curve : HyperellipticCurve genus) (branches :
  BranchIsolation.Data curve)
    (higher : 1 < curve.polynomial.natDegree) (refinement : Nat) (left right : Data.Index branches) :
    ContainsPathVertices
      (branchGrid curve branches higher
      refinement)
      (Cuts.connectorAt branches higher left right refinement) := by
  let states := branchStates curve branches higher refinement
  have leftMember := refinedState_mem_branchStates curve branches
    higher refinement left
  have rightMember := refinedState_mem_branchStates curve branches
    higher refinement right
  have leftX := (FromStates.ofStates_x_bounds states leftMember).1
  have rightX := (FromStates.ofStates_x_bounds states rightMember).1
  have leftY := (FromStates.ofStates_y_bounds states leftMember).1
  have rightY := (FromStates.ofStates_y_bounds states rightMember).1
  exact ⟨⟨leftX, leftY⟩, ⟨rightX, leftY⟩, rightX, rightY⟩

/-- Every original refined branch-box boundary vertex belongs to the shared clear-line grid. -/
theorem branchGrid_boundary {genus : Nat} (curve : HyperellipticCurve genus) (branches :
  BranchIsolation.Data curve)
    (higher : 1 < curve.polynomial.natDegree) (refinement : Nat) (index : Data.Index branches) :
    ContainsPathVertices
      (branchGrid curve branches higher
      refinement)
      (BranchCutLifts.ownerBoundaryPath (Cuts.refinedState branches higher index refinement)) :=
  FromStates.ofStates_boundary _
    (refinedState_mem_branchStates curve
    branches higher refinement index)

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BranchGrid

end
