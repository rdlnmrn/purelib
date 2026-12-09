module

public import Purelib.Curves.Superelliptic.Branches.Punctures
public import Purelib.Data.Fin.Bijection.Basic
import Purelib.Curves.Superelliptic.Branches.Punctures.Location
import Purelib.Data.Fin.Cardinality
import Purelib.Data.List.Pairwise
import Purelib.RootIsolation.Grid.Branch.Preparation

/-! # The retained branch-hole indices of the original punctured grid -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

open Purelib.Data.Fin
open Purelib.Data.List
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Grid.Branch.Preparation (FaceKind)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

/-- Read the original polynomial branch index from a bounded retained hole occurrence. -/
@[expose] def branchIndex (faces : PuncturedFaces bank) (hole : Fin faces.holes.length) :
    Fin curve.polynomial.natDegree :=
  (faces.holes.get hole).index

/-- The original ordered hole cache uses each branch index at most once. -/
theorem branchIndex_injective (faces : PuncturedFaces bank) : Function.Injective faces.branchIndex := by
  intro first last same
  rcases Nat.lt_trichotomy first.val last.val with before | equal | after
  · exact (Pairwise.pairwise_get_of_val_lt faces.holes_pairwise first last before same).elim
  · exact Fin.ext equal
  · exact (Pairwise.pairwise_get_of_val_lt faces.holes_pairwise last first after same.symm).elim

/-- Locate the original bounded hole of a supplied polynomial branch index.

The existing cell lookup follows the retained partition and returns the
same hole occurrence, with its original branch label.
-/
def locateBranchHole (faces : PuncturedFaces bank) (branch : Fin curve.polynomial.natDegree) :
    {hole : Fin faces.holes.length // faces.branchIndex hole = branch} :=
  match faces.locate (bank.cell branch) (bank.cell_mem branch) with
  | .regular position equal => ((faces.regulars.get position).unassigned branch equal).elim
  | .hole position equal =>
    ⟨position, Option.some.inj (FaceKind.branchIndex_eq_of_cell_eq bank.placement
      (.branch (faces.holes.get position).index (faces.holes.get position).cell_eq) branch equal)⟩

/-- The retained hole occurrences and the polynomial branch indices are in executable bijection. -/
def branchIndices (faces : PuncturedFaces bank) : Bijection faces.holes.length curve.polynomial.natDegree where
  forward := faces.branchIndex
  backward := fun branch => (faces.locateBranchHole branch).val
  backward_forward := fun hole => faces.branchIndex_injective (faces.locateBranchHole (faces.branchIndex hole)).property
  forward_backward := fun branch => (faces.locateBranchHole branch).property

/-- The forward branch bijection reads the actual branch label at the original bounded hole. -/
theorem branchIndices_forward (faces : PuncturedFaces bank) (hole : Fin faces.holes.length) :
    faces.branchIndices.forward hole = (faces.holes[hole.val]'hole.isLt).index := by
  unfold branchIndices branchIndex
  rfl

/-- The retained branch-hole count is exactly the degree of the original polynomial. -/
theorem holes_length_eq_degree (faces : PuncturedFaces bank) : faces.holes.length = curve.polynomial.natDegree := by
  let indices := faces.branchIndices
  exact Nat.le_antisymm
    (Cardinality.fin_card_le_of_injective_direct indices.forward indices.forward_injective)
    (Cardinality.fin_card_le_of_injective_direct indices.reverse.forward indices.reverse.forward_injective)

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
