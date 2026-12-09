module

public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts.ContactBank
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SegmentWord

/-! # Bounded cyclic partition of a face-carried loop in the original ordinary atlas -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational.Triangulation (SegmentWord)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Contacts

open Vertices.Meshes (Incidence)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {coordinates : Refinement.Coordinates refined} {retained : Coordinates sewing coordinates} {anchor : Canonical}

/-- The original prepared contact prefix, all ordered join results, and their partition outcome.

A complete result carries one certified join at every original cyclic
slot. An inconclusive result names one failed slot and keeps the whole
survey, including every other unresolved junction.
-/
public abbrev LoopPartition (contacts : Contacts sewing coordinates retained)
    (internal : coordinates.InternalContacts) (assembly : Incidence meshes)
    (word : SegmentWord vertices.coordinate assembly.triangulation anchor anchor) (budget : Nat) :=
  let source := fun entry : NativeEntry contacts internal assembly => entry.2.val
  (examined : {entries : List (NativeEntry contacts internal assembly) // entries.length ≤ budget}) ×
  (rows : DependentVector (SegmentWord.JoinAttempt source word examined.val)) ×
    PSum (DependentVector (SegmentWord.Join source word examined.val))
      {index : Fin word.val.length // SegmentWord.JoinAttempt.ready source word examined.val (rows.get index) = false}

/-- Prepare a bounded partition of the actual closed ordinary word.

The word supplies its original affine pieces and their original face
containment. The procedure computes each contact and clock from the
same saved atlas and keeps the original arrival and departure order.
The budget bounds the number of retained contact candidates considered
at each join. It supplies neither a crossing nor coverage evidence.
-/
public def prepareLoopPartition (contacts : Contacts sewing coordinates retained)
    (internal : coordinates.InternalContacts) (assembly : Incidence meshes)
    (word : SegmentWord vertices.coordinate assembly.triangulation anchor anchor) (budget : Nat) :
    LoopPartition contacts internal assembly word budget :=
  let source := fun entry : NativeEntry contacts internal assembly => entry.2.val
  let examined := contacts.nativeEntries internal assembly budget
  let rows := SegmentWord.checkJoins source word examined.val
  let result := SegmentWord.certifyJoins source word examined.val rows
  ⟨examined, rows, result⟩

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Contacts
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
