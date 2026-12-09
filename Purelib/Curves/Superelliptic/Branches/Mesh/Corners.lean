module

public import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.RootIsolation.Power.Grid.EdgeBank.Cell
import Purelib.Riemann.RootContinuation.RootOwnerFrames.Comparison
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.Fin.Bijection.Basic

/-! Original cell corners retain their global grid-sheet labels through
uniform refinement. Their same cached classifications compare local indexed
vertices at shared corners without another root-frame comparison.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.RootIsolation.Power.Frame.Preparation
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {chosenDepth : Nat}

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth}

/-- An original bounded ordinary face and its two retained corner selectors on the same uniform refinement. -/
@[expose] def Corner (_refined : Refinement cells chosenDepth) : Type := Fin faces.regulars.length × Bool × Bool

namespace Corner

/-- Read the same original bounded face occurrence. -/
@[expose] def face (corner : refined.Corner) : Fin faces.regulars.length := corner.1

/-- Read the original right-endpoint selector. -/
@[expose] def right (corner : refined.Corner) : Bool := corner.2.1

/-- Read the original upper-endpoint selector. -/
@[expose] def top (corner : refined.Corner) : Bool := corner.2.2

/-- The exact original cell corner selected by the retained horizontal and vertical endpoint flags. -/
@[expose] def point (corner : refined.Corner) : Gaussian.Basic.Canonical :=
  let box := (faces.regularAt corner.face).cell.box
  ⟨if corner.right then box.xUpper else box.xLower, if corner.top then box.yUpper else box.yLower⟩

/-- The retained corner belongs to its same original global grid. -/
theorem grid_member (corner : refined.Corner) :
    Geometry.Grid.FromStates.ContainsVertex bank.grid corner.point :=
  (faces.regularAt corner.face).cell.corner_mem (faces.regularAt corner.face).member corner.right corner.top

/-- The retained original corner occurs in the same uniformly refined local vertex bank. -/
theorem member (corner : refined.Corner) : corner.point ∈ (refined.mesh corner.face).vertices.coordinates :=
  (refined.mesh corner.face).vertices.corner_mem corner.right corner.top

/-- Read the stored local label assigned to an original grid sheet by the original corner comparison. -/
@[expose] def label (corner : refined.Corner) (sheet : Fin degree.value) : Fin degree.value :=
  ((cells.get corner.face).comparison.corners corner.right corner.top).target sheet

/-- Recover an original grid sheet from its local corner label through that same retained classification. -/
@[expose] def unlabel (corner : refined.Corner) (sheet : Fin degree.value) : Fin degree.value :=
  ((cells.get corner.face).comparison.corners corner.right corner.top).matching.backward sheet

/-- Recovering a grid sheet from its own stored local corner label returns that same original sheet. -/
theorem unlabel_label (corner : refined.Corner) (sheet : Fin degree.value) :
    corner.unlabel (corner.label sheet) = sheet :=
  ((cells.get corner.face).comparison.corners corner.right corner.top).matching.backward_forward sheet

/-- Reading the local corner label of its recovered original grid sheet returns that same local label. -/
theorem label_unlabel (corner : refined.Corner) (sheet : Fin degree.value) :
    corner.label (corner.unlabel sheet) = sheet :=
  ((cells.get corner.face).comparison.corners corner.right corner.top).matching.forward_backward sheet

/-- The original grid-root program at this same corner and original global sheet label. -/
@[expose] def gridValue (corner : refined.Corner) (sheet : Fin degree.value) : CoherentNamed :=
  ((frames.rootFrame corner.point corner.grid_member).owners sheet).value
    (frames.nonzero corner.point corner.grid_member)

/-- Equal retained corner coordinates read the same original grid-root name at every original sheet. -/
theorem gridValue_name_eq (first last : refined.Corner) (same : first.point = last.point) (sheet : Fin degree.value) :
    (first.gridValue sheet).name = (last.gridValue sheet).name :=
  frames.rootFrame_name_congr same first.grid_member last.grid_member sheet

/-- Locate the same actual refined corner vertex at its stored local label for an original global sheet. -/
@[expose] def index (corner : refined.Corner) (sheet : Fin degree.value) :
    Fin (refined.mesh corner.face).vertices.count :=
  (refined.mesh corner.face).vertices.index corner.point corner.member (corner.label sheet)

/-- Every indexed corner lift reads back its exact original base coordinate. -/
theorem index_coordinate (corner : refined.Corner) (sheet : Fin degree.value) :
    (refined.mesh corner.face).vertices.coordinate (corner.index sheet) = corner.point :=
  (refined.mesh corner.face).vertices.coordinate_index corner.point corner.member (corner.label sheet)

/-- The indexed corner lift retains the original grid-root program through its same cached classification.

Refinement preserves the complete original corner fibre. The original
grid-to-cell comparison therefore supplies this whole-program equivalence
at the retained local label, without selecting or comparing another root.
-/
def index_equivalent (corner : refined.Corner) (sheet : Fin degree.value) :
    NamedEquivalent (corner.gridValue sheet).name
      ((refined.mesh corner.face).vertices.value (corner.index sheet)).name := by
  have cached := congrArg CoherentNamed.name (refined.original_valueAt corner.face corner.point
    ((cells.get corner.face).mesh.vertices.corner_mem corner.right corner.top) (corner.label sheet))
  have indexed := congrArg CoherentNamed.name
    ((refined.mesh corner.face).vertices.value_index corner.point corner.member (corner.label sheet))
  exact Eq.ndrec (motive := fun target => NamedEquivalent (corner.gridValue sheet).name target)
    (((cells.get corner.face).comparison.corners corner.right corner.top).equivalent sheet)
    (indexed.trans cached).symm

/-- Two original local corners at the same base point retain equivalent indexed programs for the same grid sheet. -/
def index_compare (first last : refined.Corner) (same : first.point = last.point) (sheet : Fin degree.value) :
    NamedEquivalent ((refined.mesh first.face).vertices.value (first.index sheet)).name
      ((refined.mesh last.face).vertices.value (last.index sheet)).name :=
  (first.index_equivalent sheet).symm.trans
    (Eq.ndrec (motive := fun source => NamedEquivalent source
      ((refined.mesh last.face).vertices.value (last.index sheet)).name)
      (last.index_equivalent sheet) (first.gridValue_name_eq last same sheet).symm)

/-- Transport local sheet labels between two original cell corners at the same retained grid point.

The first cached corner classification is inverted by bounded finite search,
and the second cached classification supplies the target local label. Both
directions retain those same original classifications; no root comparison
or continuation is prepared.
-/
@[expose] def transport (first last : refined.Corner) (_same : first.point = last.point) :
    Fin.Bijection degree.value degree.value :=
  let source := ((cells.get first.face).comparison.corners first.right first.top).matching
  let target := ((cells.get last.face).comparison.corners last.right last.top).matching
  target.comp source.reverse

/-- The forward corner transport reads the original source preimage and the same cached target label. -/
theorem transport_forward (first last : refined.Corner) (same : first.point = last.point) (sheet : Fin degree.value) :
    (first.transport last same).forward sheet =
      last.label (first.unlabel sheet) := rfl

/-- Transport carries each original grid sheet's stored source label to its stored target label. -/
theorem transport_label (first last : refined.Corner) (same : first.point = last.point) (sheet : Fin degree.value) :
    (first.transport last same).forward (first.label sheet) = last.label sheet := by
  rewrite [first.transport_forward last same]
  exact congrArg last.label
    (((cells.get first.face).comparison.corners first.right first.top).matching.backward_forward sheet)

end Corner

/-- Enumerate the original four cell-corner occurrences once per bounded face in counterclockwise order. -/
def corners (refined : Refinement cells chosenDepth) : List refined.Corner :=
  (List.ofFn fun face : Fin faces.regulars.length => face).flatMap fun face =>
    [⟨face, false, false⟩, ⟨face, true, false⟩, ⟨face, true, true⟩, ⟨face, false, true⟩]

/-- Every original bounded cell corner occurs in the same complete corner spine. -/
theorem corner_mem (corner : refined.Corner) : corner ∈ refined.corners := by
  rcases corner with ⟨face, right, top⟩
  apply Flatten.mem_flatMap.mpr
  refine ⟨face, OfFn.Basic.mem_ofFn.mpr ⟨face, rfl⟩, ?_⟩
  cases right <;> cases top
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

end PuncturedFaces.CellMeshes.Refinement

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
