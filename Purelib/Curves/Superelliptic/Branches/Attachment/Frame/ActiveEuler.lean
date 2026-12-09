module

import Purelib.Curves.Superelliptic.Branches.Attachment.Frame.OrdinaryEuler
public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame.Active
public import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.BaseTriangulation
import Purelib.Curves.Superelliptic.Branches.Punctures.BranchIndices
import Purelib.Curves.Superelliptic.Branches.Attachment.Frame.Euler
import Purelib.Curves.Superelliptic.Branches.Attachment.AppendedIncidence
import Purelib.Curves.Superelliptic.Branches.Attachment.SharedIncidence
import Purelib.Topology.Polygon.Stokes.ActiveVertices.IncludedCount
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Geometry.Rational.Box.Basic

/-! # Euler comparison for compact cap incidences -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Geometry.Rational (Box)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}

variable {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- The ambient and compact Euler counts agree on the change when every added label is active. -/
private theorem compact_euler_add (host compactHost capped compactCapped : Int)
    (ambient added activeHost activeCapped caps : Nat)
    (before : compactHost + (ambient : Int) = host + (activeHost : Int))
    (after : compactCapped + ((ambient + added : Nat) : Int) = capped + (activeCapped : Int))
    (euler : capped = host + (caps : Int))
    (active : activeCapped = activeHost + added) :
    compactCapped = compactHost + (caps : Int) := by
  omega0

/-- A shared label occurs in the capped faces exactly when it occurs in the original fine host. -/
private theorem active_shared_iff (attached : FrameAttachment fineRealized caps) :
    let host := attached.1.val.assembly.triangulation
    let capped := attached.1.val.family.attachment.indexed.triangulation
    ∀ (hostLabels : host.ActiveVertices) (cappedLabels : capped.ActiveVertices)
      (vertex : Fin fineRealized.vertices.count),
      Fin.castAdd caps.counts.total vertex ∈ cappedLabels.labels ↔ vertex ∈ hostLabels.labels := by
  intro host capped hostLabels cappedLabels vertex
  constructor
  · intro seen
    obtain ⟨face, side, starts⟩ := (cappedLabels.mem_iff _).mp seen
    exact (hostLabels.mem_iff vertex).mpr (shared_attachment_corner_in_source attached.1.val
      face side vertex starts)
  · exact active_host_included attached hostLabels cappedLabels vertex

/-- The compact triangulation adds one to the fine host's Euler characteristic for each original branch.

Every appended label is the start of an original appended face side.
Active shared labels come from the original fine host. The retained
branch indices identify the count of cap disks with the polynomial degree.
-/
theorem capped_eulerCharacteristic_eq_host (attached : FrameAttachment fineRealized caps)
    (anchor : Fin attached.1.val.assembly.count) :
    let active := attached.prepareActiveIncidence anchor
    active.2.2.2.val.eulerCharacteristic =
      active.2.2.1.val.eulerCharacteristic + (curve.polynomial.natDegree : Int) := by
  let host := attached.1.val.assembly.triangulation
  let family := attached.1.val.family
  let capped := family.attachment.indexed.triangulation
  let included := FamilyPreparation.sourceIndex attached.1.val.assembly.count caps.counts.count family anchor
  let active := attached.prepareActiveIncidence anchor
  let hostLabels := active.1
  let cappedLabels := active.2.1
  have old := active_shared_iff attached hostLabels cappedLabels
  have fresh (vertex : Fin caps.counts.total) :
      Fin.natAdd fineRealized.vertices.count vertex ∈ cappedLabels.labels := by
    obtain ⟨face, starts⟩ := appended_label_attachment_face attached.1.val vertex
    exact (cappedLabels.mem_iff _).mpr ⟨face, 2, starts⟩
  have sourceCount := (congrArg (· + (fineRealized.vertices.count : Int))
    (congrArg (fun value => value.eulerCharacteristic) active.2.2.1.property)).trans
    (hostLabels.compact_eulerCharacteristic anchor)
  have targetCount := (congrArg (· + ((fineRealized.vertices.count + caps.counts.total : Nat) : Int))
    (congrArg (fun value => value.eulerCharacteristic) active.2.2.2.property)).trans
    (cappedLabels.compact_eulerCharacteristic included)
  have added := compact_euler_add host.eulerCharacteristic active.2.2.1.val.eulerCharacteristic
    capped.eulerCharacteristic active.2.2.2.val.eulerCharacteristic
    fineRealized.vertices.count caps.counts.total hostLabels.labels.length cappedLabels.labels.length
    caps.counts.count sourceCount targetCount (eulerCharacteristic_eq_add_capCount attached)
    (hostLabels.count_add_of_inclusion cappedLabels old fresh)
  have count := caps.counts.count_eq.trans prepared.faces.holes_length_eq_degree
  exact added.trans (congrArg (fun n : Nat => active.2.2.1.val.eulerCharacteristic + (n : Int)) count)

/-- The exact compact capped-frame Euler characteristic uses its base triangulation and original branch count. -/
theorem capped_eulerCharacteristic_eq_base (attached : FrameAttachment fineRealized caps)
    (anchor : Fin attached.1.val.assembly.count) :
    let active := attached.prepareActiveIncidence anchor
    active.2.2.2.val.eulerCharacteristic =
      (sheets : Int) * fine.2.val.baseTriangulation.triangulation.eulerCharacteristic +
        (curve.polynomial.natDegree : Int) :=
  (capped_eulerCharacteristic_eq_host attached anchor).trans
    (congrArg (· + (curve.polynomial.natDegree : Int)) (host_eulerCharacteristic_eq_base attached anchor))


/-- The retained frame supplies the original anchor for its compact Euler comparison.

The actual saved hole neighbor determines the anchor. No extra face
index or vertex-incidence proof is required from the caller.
-/
theorem compact_eulerCharacteristic_eq_base (attached : FrameAttachment fineRealized caps) :
    let active := attached.prepareActiveIncidence attached.anchorFace
    active.2.2.2.val.eulerCharacteristic =
      (sheets : Int) * fine.2.val.baseTriangulation.triangulation.eulerCharacteristic +
        (curve.polynomial.natDegree : Int) :=
  capped_eulerCharacteristic_eq_base attached attached.anchorFace

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
