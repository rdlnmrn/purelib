module
import Purelib.Polynomial.Clearance.Box.Region.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Polynomial.Elimination.Axis.Separated
import Purelib.Polynomial.Winding.Box.Basic
import Purelib.RootIsolation.State.WindingOne.Basic
import Purelib.RootIsolation.Track.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
public import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.RootIsolation.Grid.Branch.Location
import Purelib.RootIsolation.Grid.Branch.Classification

open Purelib

open Purelib.Curves.Hyperelliptic

open Purelib.Curves.Hyperelliptic.Branches

open Purelib.Curves.Hyperelliptic.Branches.BranchIsolation

open Purelib.Geometry

open Purelib.Geometry.Rational.Box

open Purelib.Polynomial

open Purelib.Polynomial.Clearance.Box

open Purelib.Polynomial.Elimination.Axis

open Purelib.Polynomial.Geometry.Grid

open Purelib.Polynomial.Winding.Box

open Purelib.Polynomial.Winding.Box.Grid.Central

open Purelib.Polynomial.Winding.Box.Region

open Purelib.RootIsolation

open Purelib.RootIsolation.Grid.Branch

open Purelib.RootIsolation.Exact

open Purelib.RootIsolation.Exact.Ownership

open Purelib.RootIsolation.State

open Purelib.RootIsolation.State.WindingOne

open Purelib.RootIsolation.Track.Newton

public section

/-!
# Exact winding classification of the common branch grid

The degree-complete branch bank leaves no room for another separated
winding-one state.  An unassigned nonzero-winding face would supply one by
finite extraction.  A selected face with winding exceeding four would supply
one in the eight-cell complement of its retained branch state.  All such
extractions are proof-only; executable classification can use the cached
branch locations instead of recomputing polynomial winding on every face.
-/

namespace Purelib.Curves.Hyperelliptic.Branches.BranchCellWinding

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Geometry.Rational (Box)
open Purelib.RootIsolation.State.WindingOne.Basic (WindingOneState)
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)
open Purelib.Polynomial.Winding.Box.Basic (quadrupledBoxWinding)
open Purelib.Polynomial.Geometry.Grid.ClearGrid (Cell)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Data curve}
  {higher : 1 < curve.polynomial.natDegree}

/-- Reuse the retained small branch state, not a fresh extraction. -/
@[expose] def state (bank : BranchCellBank curve branches higher) (index : Data.Index branches) :
    WindingOneState curve.polynomial (Cuts.Ambient curve) := (bank.rows index).location.state

/-- The retained original branch state lies strictly inside its selected grid cell. -/
theorem state_strict_cell (bank : BranchCellBank curve branches higher) (index : Data.Index branches) :
    (state bank index).box.StrictInterior (bank.cell index).box :=
      (bank.rows index).location.strict

/-- The retained original branch anchor lies strictly inside its selected grid cell. -/
theorem anchor_strict_cell (bank : BranchCellBank curve branches higher) (index : Data.Index branches) :
    (bank.cell index).box.StrictContains (state bank index).box.anchor
      :=
  ⟨(state_strict_cell bank index).left,
    (state bank index).box.x_valid.trans_lt
    (state_strict_cell bank index).right,
    (state_strict_cell bank index).bottom,
      (state bank index).box.y_valid.trans_lt
      (state_strict_cell bank index).top⟩

/-- Distinct original branch indices retain positively separated branch-state boxes. -/
theorem states_separated (bank : BranchCellBank curve branches higher) (first second : Data.Index branches)
    (different : first ≠ second) : (state bank first).box.Separated
      (state bank second).box :=
  (bank.cells_separated first second different).of_refines
    (Refinement.StrictInterior.refines
        (state_strict_cell bank
      first)) (Refinement.StrictInterior.refines
          (state_strict_cell
      bank second))

/-- The original retained state and cell families form one degree-complete separated placement. -/
private theorem placement (bank : Branches.BranchCellBank curve branches higher) :
    Classification.Placement bank.grid (state bank) bank.cell :=
  ⟨branches.count_eq, bank.cell_mem, state_strict_cell bank, bank.cells_separated,
    Box.refines_refl (Cuts.Ambient curve), fun index => (bank.cell index).box_refines⟩

/-- Degree-sharp finite maximality rules out any additional state separated from the entire retained branch bank. The
auxiliary tracks are proof-only.

The original degree-complete bank is extended by the displayed separated state using an explicit successor-index split.
Finite cardinality of those same retained states contradicts the original degree count; no new branch state is selected.
-/
theorem no_additional_state (bank : BranchCellBank curve branches higher)
    (extra : WindingOneState curve.polynomial (Cuts.Ambient curve))
    (separated : ∀ index, extra.box.Separated (state bank index).box) :
      False :=
  Classification.no_additional_state higher curve.squarefree
    (Separated.separatedAxisEliminationCertificate curve.polynomial curve.nonzero
      (BranchIsolation.degreePositive curve))
    (placement bank) extra (Box.refines_refl (Cuts.Ambient curve))
      (Box.refines_refl (Cuts.Ambient curve)) separated

/-- Present the original grid cell and its boundary clearance as a clear region in the same ambient box.

The original box, ambient refinement, properness and boundary-clearance fields are retained exactly. This view performs
no extraction, clearance search or branch classification. -/
@[expose] def region (cell : Cell curve.polynomial (Cuts.Ambient curve)) : Region.ClearRegion curve.polynomial
  (Cuts.Ambient curve) :=
  ⟨cell.box, cell.box_refines, cell.box_proper, cell.boundaryClearance⟩

include higher in
/-- Every original clear grid cell has nonnegative raw winding for the squarefree curve polynomial. -/
theorem winding_nonnegative (cell : Cell curve.polynomial (Cuts.Ambient curve)) : 0 ≤
  quadrupledBoxWinding curve.polynomial cell.box :=
  Classification.winding_nonnegative higher curve.squarefree
    (Separated.separatedAxisEliminationCertificate curve.polynomial curve.nonzero
      (BranchIsolation.degreePositive curve))
    cell

section
open Purelib.Curves.Hyperelliptic.Branches.BranchCellWinding
/-- A cell retaining its original strict interior winding-one state has raw winding at least four. -/
theorem selected_winding_ge_four (bank : BranchCellBank curve branches higher) (index : Data.Index branches) :
    4 ≤ quadrupledBoxWinding curve.polynomial (bank.cell index).box :=
  Classification.selected_winding_ge_four higher curve.squarefree
    (Separated.separatedAxisEliminationCertificate curve.polynomial curve.nonzero
      (BranchIsolation.degreePositive curve))
    (placement bank) index

/-- A face containing no selected branch has exactly zero winding. -/
theorem unassigned_winding_zero (bank : BranchCellBank curve branches higher) (cell : Cell
  curve.polynomial (Cuts.Ambient curve))
    (member : cell ∈ bank.grid.cells) (unassigned : ∀ index, cell ≠ bank.cell index) :
    quadrupledBoxWinding curve.polynomial cell.box = 0 :=
  Classification.unassigned_winding_zero higher curve.squarefree
    (Separated.separatedAxisEliminationCertificate curve.polynomial curve.nonzero
      (BranchIsolation.degreePositive curve))
    (placement bank) cell member unassigned

/-- Each selected face has exactly one branch in the raw normalization. Any positive remainder would extract a forbidden
additional separated state. -/
theorem selected_winding_four (bank : BranchCellBank curve branches higher) (index : Data.Index branches) :
    quadrupledBoxWinding curve.polynomial (bank.cell index).box = 4 :=
  Classification.selected_winding_four higher curve.squarefree
    (Separated.separatedAxisEliminationCertificate curve.polynomial curve.nonzero
      (BranchIsolation.degreePositive curve))
    (placement bank) index

end

/-- Promote the actual grid face to a winding-one state using its retained four line certificates. This performs no root
extraction or new clearance search, and retains the strictly enclosed original branch witness. -/
@[expose] def ramifiedState (bank : BranchCellBank curve branches higher) (index : Data.Index branches) :
    WindingOneState curve.polynomial (Cuts.Ambient curve) :=
  let cell := bank.cell index
  { box := cell.box
    refinesAmbient := cell.box_refines
    proper := cell.box_proper
    clearance := cell.boundaryClearance
    rawWindingFour := selected_winding_four bank index
    ambientLeftClearance := cell.horizontal.lower.clearance
    ambientRightClearance := cell.horizontal.upper.clearance
    ambientBottomClearance := cell.vertical.lower.clearance
    ambientTopClearance := cell.vertical.upper.clearance }

/-- The original retained branch state remains strictly inside the promoted ramified grid state. -/
theorem ramifiedState_owns (bank : BranchCellBank curve branches higher) (index : Data.Index branches) :
    (state bank index).box.StrictInterior
      (ramifiedState bank index).box :=
      state_strict_cell bank index

/-- The promoted ramified grid state lies within its original isolated branch box. -/
theorem ramifiedState_refines_original (bank : BranchCellBank curve branches higher) (index : Data.Index
  branches) :
    (ramifiedState bank index).box.Refines (branches.track higher
      index).initial.box := bank.cell_refines_original index

end Purelib.Curves.Hyperelliptic.Branches.BranchCellWinding
