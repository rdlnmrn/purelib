module
import Purelib.Data.List.Membership
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic

import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.MagnitudeBank
import Purelib.Data.Vector.Dependent
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedFaceLookup
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Hyperelliptic.Branches.BranchFaceClassification
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Polynomial.Geometry.Grid.CellBoundary
import Purelib.Topology.Mesh.RetracingWords
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.HoleAreaRequests
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchCircuits
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.BranchRemainders
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedBoundaryLoops
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Surface.Sewing.PrimitiveSewing

open Purelib.Curves.Hyperelliptic.Branches.BranchIsolation hiding Gaussian

open Purelib.Polynomial.Geometry.Grid

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib

open Purelib.Polynomial

open Purelib.Curves.Hyperelliptic

public section

/-! Look up the existing physical hole for each branch label and retain one
area request per hole. A proved reindexing identifies the resulting sum with
the entire physical-hole list, not an unrelated enumeration of boundaries. -/

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.HoleBank

open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian

open Purelib.Topology.Polygon.Stokes

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base}
  {domains : Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
    {differential : Differentials.Basic.Differential genus}

/-- The original physical hole and its paid area request for one retained branch label.

The certified location and branch equality keep the request tied to the actual physical-hole list. -/
structure HoleRowRequest (fixed : Face.MagnitudeBank.FaceMagnitudeBank domains
  differential) (target : Fraction.Rational)
    (branch : Data.Index branches) where
  /-- The actual physical-hole location in the original face list. -/ location : Meshes.PuncturedGridFaces.HoleLocation
    base.faces.holes (base.bank.cell branch)
  /-- The retained physical hole has the requested original branch label. -/ branch_eq : location.hole.index = branch
  /-- The paid area request on that exact retained physical hole. -/ request :
    HoleAreaRequests.HoleAreaRequest fixed location.hole target

constructive_injectivity HoleRowRequest

namespace HoleRowRequest

variable {fixed : Face.MagnitudeBank.FaceMagnitudeBank domains differential} {target
  : Fraction.Rational} {branch : Data.Index branches}

/-- Find the original physical hole for the branch label and prepare its paid area request. -/
@[expose] def build (fixed : Face.MagnitudeBank.FaceMagnitudeBank domains
  differential) (target : Fraction.Rational) (positive : 0 < target)
    (branch : Data.Index branches) :
      HoleRowRequest fixed target branch :=
  match base.faces.locateCell (base.bank.cell branch) (base.bank.cell_mem branch) with
  | .regular found => (found.face.unassigned branch found.cell_eq).elim
  | .hole found => ⟨found, Branches.BranchFaceClassification.FaceKind.branch_unique found.hole.cell_eq
    found.cell_eq, HoleAreaRequests.HoleAreaRequest.build fixed found.hole
    target positive⟩

/-- The selected physical hole belongs to the original complete hole list. -/
theorem retained (row : HoleRowRequest fixed target branch) :
  row.location.hole ∈ base.faces.holes :=
  row.location.indexed ▸ List.getElem_mem row.location.index.isLt

/-- Original holes with the same branch label have the same lifted physical boundary. -/
private theorem boundary_eq {first last : Meshes.PuncturedGridFaces.BranchHole base.bank.toBranchCellBank} (same :
  first.index = last.index) :
    first.liftedBoundary lifted.vertices lifted.edges = last.liftedBoundary lifted.vertices lifted.edges := by
  rcases first with ⟨index, cell, member, cellEq, state, boxEq⟩
  rcases last with ⟨other, otherCell, otherMember, otherEq, otherState, otherBoxEq⟩
  change index = other at same
  cases same
  cases cellEq
  cases otherEq
  rfl

/-- The retained request's physical boundary equals that of any original hole with the same branch label. -/
theorem boundary_readback (row : HoleRowRequest fixed target branch)
  (hole : Meshes.PuncturedGridFaces.BranchHole base.bank.toBranchCellBank)
    (same : hole.index = branch) :
    row.location.hole.liftedBoundary lifted.vertices lifted.edges = hole.liftedBoundary lifted.vertices lifted.edges :=
  HoleRowRequest.boundary_eq (row.branch_eq.trans same.symm)

/-- Twice the retained branch hole area plus its original clockwise physical boundary area meets the requested target at
every sufficient stage. -/
theorem accurate (row : HoleRowRequest fixed target branch) (bank :
  BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank lifted) (sheet : Fin 2)
    {stage : Nat} {shared : Face.PrimitiveData.FacePrimitiveBank differential stage
      domains} (readings : TrianglePrimitiveReadings.TriangleReadings shared
      lifted.mesh)
    (later : row.request.index ≤ stage) :
    let value := CanonicalEdgeValues.edgeValuation lifted.mesh readings.values
    Gaussian.Norm.Basic.normSq (bank.holeArea value branch sheet + bank.holeArea value branch sheet +
      Topology.Mesh.RetracingWords.wordArea value (row.location.hole.liftedBoundary lifted.vertices lifted.edges)) ≤
        target := by
  have bound := row.request.corrected_accurate row.retained bank sheet readings later
  dsimp only at bound ⊢
  rw [row.branch_eq] at bound
  change Fraction.Order.Basic.LessEqual _ _ at bound ⊢
  simpa only [Gaussian.Norm.Basic.normSq_eq_canonical] using bound

end HoleRowRequest

/-- One retained physical-hole area request per original branch label, with a cached common sufficient stage. -/
structure HoleRequestBank (fixed : Face.MagnitudeBank.FaceMagnitudeBank domains
  differential) (target : Fraction.Rational) where
  /-- The dependent bank of original hole requests indexed by branch labels. -/ rows : Vector.DependentVector (fun
    branch : Data.Index branches =>
    HoleRowRequest fixed target branch)
  /-- The cached common sufficient stage. -/ index : Nat
  /-- The sufficient stage is exactly the maximum of all retained row stages. -/ index_eq : index = rows.maximum (fun _
    row => row.request.index)

constructive_injectivity HoleRequestBank

namespace HoleRequestBank

variable {fixed : Face.MagnitudeBank.FaceMagnitudeBank domains differential} {target
  : Fraction.Rational}

/-- Prepare every original branch hole request and cache their maximum sufficient stage. -/
@[expose] def build (fixed : Face.MagnitudeBank.FaceMagnitudeBank domains
  differential) (target : Fraction.Rational) (positive : 0 < target) :
  HoleRequestBank fixed target :=
  let rows := Vector.DependentVector.ofFn (HoleRowRequest.build
    fixed target positive)
  ⟨rows, rows.maximum (fun _ row => row.request.index), rfl⟩

/-- Every retained row request is ready by the common bank stage. -/
theorem index_ge (requests : HoleRequestBank fixed target) (branch :
  Data.Index branches) :
    (requests.rows.get branch).request.index ≤ requests.index := by
  rw [requests.index_eq]
  exact requests.rows.get_le_maximum (fun _ row => row.request.index) branch

/-- Read the actual lifted physical boundary area of the retained hole for a branch label. -/
@[expose] def physicalArea (requests : HoleRequestBank fixed target)
  (value : OrientedEdge lifted.vertices.count → Gaussian.Basic.Canonical)
    (branch : Data.Index branches) : Gaussian :=
  Topology.Mesh.RetracingWords.wordArea value ((requests.rows.get branch).location.hole.liftedBoundary lifted.vertices
    lifted.edges)

/-- A finite indicator sum over distinct keys returns the supplied value when the requested key occurs. -/
private theorem sum_unique {Alpha : Type} {count : Nat} (key : Alpha → Fin count) (index : Fin count) (value :
  Gaussian.Basic.Canonical) :
    ∀ (entries : List Alpha), entries.Pairwise (fun first second => key first ≠ key second) →
      (∃ entry ∈ entries, key entry = index) →
      CellBoundary.sumValues (fun entry => if key entry = index then value else 0) entries = value
  | [], _, found => by obtain ⟨_, member, _⟩ := found; cases member
  | head :: tail, unique, found => by
      by_cases same : key head = index
      · rw [CellBoundary.sumValues, ite_eq_left same]
        have tailZero : CellBoundary.sumValues (fun entry => if key entry = index then value else 0) tail
          = 0 := by
          rw [CellBoundary.sumValues_congr _ (fun _ => 0) tail (by
            intro entry member
            have different : key entry ≠ index := fun equal =>
              (List.pairwise_cons.mp unique).1 entry member (same.trans equal.symm)
            rw [ite_eq_right different]), CellBoundary.sumValues_zero]
        rw [tailZero, add_zero]
      · rw [CellBoundary.sumValues, ite_eq_right same, zero_add]
        apply HoleRequestBank.sum_unique key index
          value tail (List.pairwise_cons.mp unique).2
        obtain ⟨entry, member, equal⟩ := found
        rcases Data.List.Membership.mem_cons.mp member with rfl | member
        · exact (same equal).elim
        · exact ⟨entry, member, equal⟩

/-- Completeness and uniqueness of both retained lists, not their lengths,
justify the sum reindexing. Only finite indicator sums are used. -/
theorem physical_sum (requests : HoleRequestBank fixed target) (value
  : OrientedEdge lifted.vertices.count → Gaussian.Basic.Canonical)
    {bank : BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank lifted} {sheet : Fin
      2} (ordered : BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank.Ordered bank
      sheet) :
    CellBoundary.sumValues (requests.physicalArea value) ordered.prepared.labels =
      CellBoundary.sumValues (fun hole => Topology.Mesh.RetracingWords.wordArea value (hole.liftedBoundary
        lifted.vertices lifted.edges)) base.faces.holes := by
  have expand (branch : Data.Index branches) :
      requests.physicalArea value branch = CellBoundary.sumValues
        (fun hole => if hole.index = branch then requests.physicalArea value branch else 0) base.faces.holes :=
    (HoleRequestBank.sum_unique (fun hole => hole.index) branch _
      base.faces.holes base.faces.holes_pairwise (base.faces.hole_complete branch)).symm
  rw [CellBoundary.sumValues_congr _ _ ordered.prepared.labels (fun branch _ => expand branch),
    CellBoundary.sumValues_swap]
  apply CellBoundary.sumValues_congr
  intro hole _
  have scalar : CellBoundary.sumValues (fun branch => if hole.index = branch then requests.physicalArea
    value branch else 0) ordered.prepared.labels =
      CellBoundary.sumValues (fun branch => if branch = hole.index then requests.physicalArea value
        hole.index else 0) ordered.prepared.labels := by
    apply CellBoundary.sumValues_congr
    intro branch _
    by_cases same : branch = hole.index
    · cases same
      rw [ite_eq_left rfl]
    · rw [ite_eq_right same, ite_eq_right (Ne.symm same)]
  rw [scalar, HoleRequestBank.sum_unique (fun branch => branch)
    hole.index _ ordered.prepared.labels ordered.prepared.unique
    ⟨hole.index, ordered.complete hole.index, rfl⟩]
  exact congrArg (Topology.Mesh.RetracingWords.wordArea value) ((requests.rows.get hole.index).boundary_readback hole
    rfl)

end HoleRequestBank
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.HoleBank
