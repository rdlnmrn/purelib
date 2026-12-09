module

public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.Counts
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Reverse
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Geometry.Rational.Box.Basic

/-! # Face counts of the attached cap family -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Geometry.Rational (Box)
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)

open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon
open Collar.SeparatedBalancedPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- An attached cap row balances its original inner vertices and its actual fine hole word.

The face list, the inner size and the opposite hole word all read the
same saved bounded row of the cap family.
-/
theorem row_disk_count (family : Fin caps.counts.count) :
    (rowTriangles fineRealized caps family).length + 2 = 2 * caps.counts.sizes family.val +
      ((caps.boundaries.get (Fin.cast caps.counts.count_eq family)).indexedEdges fineRealized.identified).length := by
  let hole := Fin.cast caps.counts.count_eq family
  let geometry := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let boundary := caps.boundaries.get hole
  have disk := PreparedCapAt.disk_count (path := geometry.retainedPath)
    (polygon := geometry.polygon) (collar := geometry.collar) cap
  have order := PreparedCapAt.boundary_reordering (path := geometry.retainedPath)
    (polygon := geometry.polygon) (collar := geometry.collar) cap boundary
  have actual := order.length_eq.trans ((Map.length_map _ _).trans
    ((Reverse.length_reverse _).trans (Map.length_map _ _)))
  change (rowTriangles fineRealized caps family).length + 2 =
    2 * caps.counts.sizes family.val + (boundary.indexedEdges fineRealized.identified).length
  exact disk.trans (congrArg (2 * caps.counts.sizes family.val + ·) actual)

/-- Pointwise disk counts add in the original family order and flatten its actual boundary words. -/
private theorem sum_disk_counts {Alpha : Type _} : ∀ (count : Nat) (faces vertices : Nat → Nat)
    (words : Fin count → List Alpha),
    (∀ family : Fin count, faces family.val + 2 = 2 * vertices family.val + (words family).length) →
    Fin.Family.total count faces + 2 * count =
      2 * Fin.Family.total count vertices + (List.ofFn words).flatten.length
  | 0, _, _, _, _ => rfl
  | count + 1, faces, vertices, words, disk => by
    let first : Fin (count + 1) := ⟨0, Nat.zero_lt_succ count⟩
    have head : faces 0 + 2 = 2 * vertices 0 + (words first).length := disk first
    have tail := sum_disk_counts count (fun index => faces (index + 1))
      (fun index => vertices (index + 1)) (fun index => words index.succ) (fun index => disk index.succ)
    rw [OfFn.Basic.ofFn_succ, List.flatten_cons, Append.length_append]
    change faces 0 + Fin.Family.total count (fun index => faces (index + 1)) + 2 * (count + 1) =
      2 * (vertices 0 + Fin.Family.total count (fun index => vertices (index + 1))) +
        ((words first).length + (List.ofFn fun index : Fin count => words index.succ).flatten.length)
    omega0

namespace FrameAttachment

/-- The retained cap face total balances the introduced vertices and all consumed fine hole edges.

The attachment's own face-size table reads the original cap rows. The
retained inner sizes add to their saved total, and the exact concatenated
hole word keeps every original hole edge in order.
-/
theorem cap_total_disk_count (attached : FrameAttachment fineRealized caps) :
    let family := attached.1.val.family
    family.total + 2 * caps.counts.count =
      2 * caps.counts.total + (caps.boundaries.indexedEdges fineRealized.identified).length := by
  let family := attached.1.val.family
  let holeWord := fun hole : Fin prepared.faces.holes.length =>
    (caps.boundaries.get hole).indexedEdges fineRealized.identified
  let words := fun index : Fin caps.counts.count => holeWord (Fin.cast caps.counts.count_eq index)
  have disk (index : Fin caps.counts.count) :
      family.sizes index.val + 2 = 2 * caps.counts.sizes index.val + (words index).length :=
    (congrArg (· + 2) (family.size_eq index)).trans (row_disk_count (caps := caps) index)
  have word := congrArg (fun blocks => blocks.flatten.length) (OfFn.Basic.ofFn_cast caps.counts.count_eq holeWord)
  change family.total + 2 * caps.counts.count =
    2 * caps.counts.total + (caps.boundaries.indexedEdges fineRealized.identified).length
  calc
    _ = Fin.Family.total caps.counts.count family.sizes + 2 * caps.counts.count :=
      congrArg (· + 2 * caps.counts.count) family.total_eq
    _ = 2 * Fin.Family.total caps.counts.count caps.counts.sizes + (List.ofFn words).flatten.length :=
      sum_disk_counts caps.counts.count family.sizes caps.counts.sizes words disk
    _ = _ := congrArg₂ Nat.add (congrArg (2 * ·) caps.counts.total_eq.symm) word

end FrameAttachment
end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
