module

public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame
import Purelib.Topology.Surface.Triangulation.Euler.Cells
public import Purelib.Topology.Surface.Triangulation.Euler
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Curves.Superelliptic.Branches.Attachment.CapCounts
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Geometry.Rational.Box.Basic

/-! # Euler balance of the fine ordinary mesh with its retained caps -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Geometry.Rational (Box)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment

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

/-- The actual capped triangulation balances the original fine counts and the saved cap additions.

The retained selected hole word counts the boundary edges consumed by the caps.
The same saved cap family supplies the appended vertex and face counts.
-/
theorem eulerCharacteristic_balance (attached : FrameAttachment fineRealized caps) :
    let source := attached.1.val.assembly.triangulation
    let family := attached.1.val.family
    let holes := caps.boundaries.indexedEdges fineRealized.identified
    let target := family.attachment.indexed.triangulation
    2 * target.eulerCharacteristic + (family.total : Int) =
      2 * source.eulerCharacteristic + 2 * (caps.counts.total : Int) + (holes.length : Int) := by
  let source := attached.1.val.assembly.triangulation
  let family := attached.1.val.family
  let boundary := attached.1.val.boundary
  let holes := caps.boundaries.indexedEdges fineRealized.identified
  let residual := boundary.frameEdges
  let target := family.attachment.indexed.triangulation
  let vertex : Fin fineRealized.vertices.count → Fin (fineRealized.vertices.count + caps.counts.total) :=
    Fin.castAdd caps.counts.total
  have boundaryCount : target.boundary.length = residual.length :=
    (congrArg List.length attached.1.property).trans
      (Map.length_map (VertexSewing.OrientedEdge.map vertex) residual)
  have originalBoundaryCount : source.boundary.length = holes.length + residual.length :=
    (boundary.boundary_reordering caps.boundaries).length_eq.trans (Append.length_append holes residual)
  have sourceRead : 2 * source.eulerCharacteristic =
      2 * (fineRealized.vertices.count : Int) - (source.boundary.length : Int) -
        (attached.1.val.assembly.count : Int) :=
    source.twice_eulerCharacteristic
  have targetRead : 2 * target.eulerCharacteristic =
      2 * ((fineRealized.vertices.count + caps.counts.total : Nat) : Int) -
        (target.boundary.length : Int) - (family.attachment.triangles.length : Int) :=
    target.twice_eulerCharacteristic
  have faceCount : attached.1.val.assembly.count + family.total = family.attachment.triangles.length := family.length_eq
  change 2 * target.eulerCharacteristic + (family.total : Int) =
    2 * source.eulerCharacteristic + 2 * (caps.counts.total : Int) + (holes.length : Int)
  omega0

/-- The Euler balance simplifies when the added faces and consumed edges come from disks. -/
private theorem add_disks_euler (before after : Int) (faces vertices edges disks : Nat)
    (attachment : 2 * after + (faces : Int) = 2 * before + 2 * (vertices : Int) + (edges : Int))
    (disk : faces + 2 * disks = 2 * vertices + edges) :
    after = before + (disks : Int) := by
  omega0

/-- The capped fine triangulation gains one in Euler characteristic for each retained branch cap.

The count uses the full retained vertex index sets, including labels
identified by sewing. It reads the faces and inner vertices from the
actual attachment and counts the consumed fine edges from the saved hole words.
-/
theorem eulerCharacteristic_eq_add_capCount (attached : FrameAttachment fineRealized caps) :
    let source := attached.1.val.assembly.triangulation
    let family := attached.1.val.family
    let target := family.attachment.indexed.triangulation
    target.eulerCharacteristic = source.eulerCharacteristic + (caps.counts.count : Int) := by
  let source := attached.1.val.assembly.triangulation
  let family := attached.1.val.family
  let target := family.attachment.indexed.triangulation
  let holes := caps.boundaries.indexedEdges fineRealized.identified
  exact add_disks_euler source.eulerCharacteristic target.eulerCharacteristic
    family.total caps.counts.total holes.length caps.counts.count
    (eulerCharacteristic_balance attached) (cap_total_disk_count attached)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
