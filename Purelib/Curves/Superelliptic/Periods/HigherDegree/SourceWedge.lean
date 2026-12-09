module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeFaces
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Fin.Cyclic.Successor
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Map
import Purelib.Data.Nat.Order
public import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Integration.Polynomial.Gaussian.Pullback.SubdividedWedge
public import Purelib.Topology.Polygon.Stokes
public import Purelib.Topology.Surface.Boundary.BoundaryCaps
public import Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment
public import Purelib.Topology.Surface.Boundary.BoundaryContactSources
public import Purelib.Topology.Surface.Sewing.SewingForest
public import Purelib.Topology.Surface.Sewing.PrimitiveSewing
public import Purelib.Topology.Surface.Sewing.SewingConnected
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Order
public import Purelib.Topology.Surface.Word.ProjectedEdgePairs

/-! # Closed-surface source-wedge vanishing stage for any pair of normalized differentials -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive (dyadicTriangleBoundaryWedge)
open Purelib.Topology.Polygon.Stokes
  (EdgeReordering OrientedEdge OrientedTriangle PrimitivePoint Triangulation
    triangleEdgeOccurrences triangleWedgeArea)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (DiskClosure Indexed)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
  (ContactBank SourceContact SourceEdge sourceContacts_cyclic)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)

section PureBudget

/-- Pure topological combination of decoupled region face/contact bounds and existential depths
into `< (target / 4) / 4` (zero superelliptic binders). -/
public theorem closedSurface_exists_depth_lt
    {vertices finiteVertices sourceCount capCount diskCount : Nat}
    {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
    (embedInj : Function.Injective embed)
    {selected remaining : List (List (OrientedEdge vertices))}
    {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
    (finite : FamilyPreparation surface embed selected remaining capCount triangles)
    (capIndexed : (row : Fin capCount) → Indexed (triangles row))
    {words : Fin diskCount → List (OrientedEdge finiteVertices)}
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    (frameReord : EdgeReordering finite.attachment.indexed.triangulation.boundary (List.ofFn words).flatten)
    (noRev : ∀ edge ∈ finite.attachment.indexed.triangulation.boundary,
      edge.reverse ∉ triangleEdgeOccurrences finite.attachment.indexed.triangulation.faces)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    (unique : (triangleEdgeOccurrences closed.2.val.attachment.indexed.triangulation.faces).Nodup)
    (bank : ContactBank polygon.patch.assembly)
    (pairing : ProjectedEdgePairing polygon.patch.cut.vertexLabels polygon.patch.cut.boundary)
    (emptyBoundary : pairing.boundary = [])
    (contacts : BoundaryContactBank polygon.patch.cut pairing)
    (originalContacts : contacts = BoundaryContactBank.build polygon.patch.cut pairing)
    (ordL ordR : Fin sourceCount → PrimitiveValues 3)
    (capL capR : (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (diskL diskR : (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (ordRead : Fin sourceCount → Canonical → PrimitivePoint)
    (capRead : (row : Fin capCount) → Fin (triangles row).length → Canonical → PrimitivePoint)
    (diskRead : (row : Fin diskCount) → Fin (closed.1.get row).1.length → Canonical → PrimitivePoint)
    (ordPt : Fin sourceCount → Fin 3 → Canonical)
    (capPt : (row : Fin capCount) → Fin (triangles row).length → Fin 3 → Canonical)
    (diskPt : (row : Fin diskCount) → Fin (closed.1.get row).1.length → Fin 3 → Canonical)
    (target t : Rational)
    (hBudget : 2 * ((closed.2.val.attachment.triangles.length : Rational) ^ 2 * t) +
      4 * ((bank.entries.length : Rational) ^ 2 * t) +
      4 * ((pairing.pairs.length : Rational) ^ 2 * t) < (target / 4) / 4)
    (dOrd dCap dDisk : Nat)
    (hOrdFace : ∀ d, dOrd ≤ d → ∀ i : Fin sourceCount,
      triangleWedgeArea ⟨ordL i 0, ordR i 0⟩ ⟨ordL i 1, ordR i 1⟩ ⟨ordL i 2, ordR i 2⟩ =
        triangleWedgeArea (ordRead i (ordPt i 0)) (ordRead i (ordPt i 1)) (ordRead i (ordPt i 2)) ∧
      normSq (dyadicTriangleBoundaryWedge (ordRead i) (ordPt i 0) (ordPt i 1) (ordPt i 2) d) ≤ t)
    (hCapFace : ∀ d, dCap ≤ d → ∀ (r : Fin capCount) (i : Fin (triangles r).length),
      triangleWedgeArea ⟨capL r i 0, capR r i 0⟩ ⟨capL r i 1, capR r i 1⟩ ⟨capL r i 2, capR r i 2⟩ =
        triangleWedgeArea (capRead r i (capPt r i 0)) (capRead r i (capPt r i 1)) (capRead r i (capPt r i 2)) ∧
      normSq (dyadicTriangleBoundaryWedge (capRead r i) (capPt r i 0) (capPt r i 1) (capPt r i 2) d) ≤ t)
    (hDiskFace : ∀ d, dDisk ≤ d → ∀ (c : Fin diskCount) (i : Fin (closed.1.get c).1.length),
      triangleWedgeArea ⟨diskL c i 0, diskR c i 0⟩ ⟨diskL c i 1, diskR c i 1⟩ ⟨diskL c i 2, diskR c i 2⟩ =
        triangleWedgeArea (diskRead c i (diskPt c i 0)) (diskRead c i (diskPt c i 1)) (diskRead c i (diskPt c i 2)) ∧
      normSq (dyadicTriangleBoundaryWedge (diskRead c i) (diskPt c i 0) (diskPt c i 1) (diskPt c i 2) d) ≤ t)
    (hOrdOrd : ∀ d (c : SourceContact surface.faces),
      c.left.last = cyclicSuccessor (by decide) c.left.first ∧
        c.right.last = cyclicSuccessor (by decide) c.right.first →
      normSq (dyadicDefectOf ordRead ordPt d c.left + dyadicDefectOf ordRead ordPt d c.right) ≤ t)
    (hCapCap : ∀ d, dCap ≤ d → ∀ (c : SourceContact finite.attachment.indexed.faces),
      sourceCount ≤ c.left.source.val → sourceCount ≤ c.right.source.val →
      c.left.last = cyclicSuccessor (by decide) c.left.first ∧
        c.right.last = cyclicSuccessor (by decide) c.right.first →
      ∃ (row : Fin capCount) (e1 e2 : SourceEdge (triangles row).length),
        c.left = finite.embedSource (.inr ⟨row, e1⟩) ∧
        c.right = finite.embedSource (.inr ⟨row, e2⟩) ∧
        normSq (dyadicDefectOf (capRead row) (capPt row) d e1 +
          dyadicDefectOf (capRead row) (capPt row) d e2) ≤ t)
    (fanN2 : Fin capCount → Nat) (fanN3 : (r : Fin capCount) → Fin (fanN2 r) → Nat)
    (fanOrdAt : (r : Fin capCount) → (i : Fin (fanN2 r)) → Fin (fanN3 r i) → SourceEdge sourceCount)
    (fanCapAt : (r : Fin capCount) → (i : Fin (fanN2 r)) → Fin (fanN3 r i) → SourceEdge (triangles r).length)
    (hFanLoc : ∀ (c : SourceContact finite.attachment.indexed.faces),
      c.left.source.val < sourceCount → sourceCount ≤ c.right.source.val →
      c.left.last = cyclicSuccessor (by decide) c.left.first ∧
        c.right.last = cyclicSuccessor (by decide) c.right.first →
      ∃ (r : Fin capCount) (i : Fin (fanN2 r)) (k : Fin (fanN3 r i)),
        c.left = finite.attachSource (fanOrdAt r i k) ∧
        c.right = finite.embedSource (.inr ⟨r, fanCapAt r i k⟩))
    (hFanBound : ∃ dFan : Nat, ∀ d, dFan ≤ d → ∀ (r : Fin capCount) (i : Fin (fanN2 r)) (k : Fin (fanN3 r i)),
      normSq (dyadicDefectOf ordRead ordPt d (fanOrdAt r i k) +
        dyadicDefectOf (capRead r) (capPt r) d (fanCapAt r i k)) ≤ t)
    (hDiskDisk : ∀ d (row : Fin diskCount) (c : SourceContact (closed.1.get row).2.val.triangulation.faces),
      normSq (dyadicDefectOf (diskRead row) (diskPt row) d c.left +
        dyadicDefectOf (diskRead row) (diskPt row) d c.right) ≤ t)
    (rimN2 : Fin diskCount → Nat)
    (rimOrdAt : (c : Fin diskCount) → Fin (rimN2 c) → SourceEdge sourceCount)
    (rimDiskAt : (c : Fin diskCount) → Fin (rimN2 c) → SourceEdge (closed.1.get c).1.length)
    (hRimLoc : ∀ (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces),
      contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
        contact.right.last = cyclicSuccessor (by decide) contact.right.first →
      ∀ (finSide diskSide : SourceEdge closed.2.val.attachment.triangles.length),
        (finSide = contact.left ∧ diskSide = contact.right) ∨
          (finSide = contact.right ∧ diskSide = contact.left) →
        finSide.source.val < finite.attachment.triangles.length →
        finite.attachment.triangles.length ≤ diskSide.source.val →
        ∃ (c : Fin diskCount) (p : Fin (rimN2 c)),
          finSide = closed.2.val.attachSource (finite.attachSource (rimOrdAt c p)) ∧
          diskSide = closed.2.val.embedSource (.inr ⟨c, rimDiskAt c p⟩))
    (hRimBound : ∃ dRim : Nat, ∀ d, dRim ≤ d → ∀ (c : Fin diskCount) (p : Fin (rimN2 c)),
      normSq (dyadicDefectOf ordRead ordPt d (rimOrdAt c p) +
        dyadicDefectOf (diskRead c) (diskPt c) d (rimDiskAt c p)) ≤ t) :
    let valL := closed.2.val.cornerValues (finite.cornerValues ordL capL) diskL
    let valR := closed.2.val.cornerValues (finite.cornerValues ordR capR) diskR
    normSq (sumFin fun f => triangleWedgeArea ⟨valL f 0, valR f 0⟩ ⟨valL f 1, valR f 1⟩ ⟨valL f 2, valR f 2⟩) <
      (target / 4) / 4 := by
  intro valL valR
  rcases hFanBound with ⟨dFan, hdFan⟩
  rcases hRimBound with ⟨dRim, hdRim⟩
  let d := max dOrd (max dCap (max dDisk (max dFan dRim)))
  have hDOrd : dOrd ≤ d := Nat.Order.le_max_left _ _
  have hDCap : dCap ≤ d := (Nat.Order.le_max_left _ _).trans (Nat.Order.le_max_right _ _)
  have hDDisk : dDisk ≤ d :=
    (Nat.Order.le_max_left _ _).trans ((Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_right _ _))
  have hDFan : dFan ≤ d :=
    (Nat.Order.le_max_left _ _).trans ((Nat.Order.le_max_right _ _).trans
      ((Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_right _ _)))
  have hDRim : dRim ≤ d :=
    (Nat.Order.le_max_right _ _).trans ((Nat.Order.le_max_right _ _).trans
      ((Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_right _ _)))
  let read := attachFaceFun closed.2.val (attachFaceFun finite ordRead capRead) diskRead
  let pt := attachFaceFun closed.2.val (attachFaceFun finite ordPt capPt) diskPt
  let defect := dyadicDefectOf read pt d
  have hFace := closedAttach_wedge_of_native finite closed ordL ordR capL capR diskL diskR
    ordRead capRead diskRead ordPt capPt diskPt d t
    (hOrdFace d hDOrd) (hCapFace d hDCap) (hDiskFace d hDDisk)
  have hContact := closedAttach_contact_defect_le embedInj finite capIndexed closed frameReord noRev
    ordRead capRead diskRead ordPt capPt diskPt d t
    (hOrdOrd d) (hCapCap d hDCap)
    (fun c hL hR hCyc =>
      (hFanLoc c hL hR hCyc).elim fun r h1 => h1.elim fun i h2 => h2.elim fun k h3 =>
        ⟨fanOrdAt r i k, r, fanCapAt r i k, h3.1, h3.2, hdFan d hDFan r i k⟩)
    (hDiskDisk d)
    (fun contact hCyc finSide diskSide orient inFin inDisk =>
      (hRimLoc contact hCyc finSide diskSide orient inFin inDisk).elim fun c h1 => h1.elim fun p h2 =>
        ⟨rimOrdAt c p, c, rimDiskAt c p, h2.1, h2.2, hdRim d hDRim c p⟩)
  have hSumEq :
      sumFin (fun f => triangleWedgeArea ⟨valL f 0, valR f 0⟩ ⟨valL f 1, valR f 1⟩ ⟨valL f 2, valR f 2⟩) =
        sumFin (fun f => dyadicTriangleBoundaryWedge (read f) (pt f 0) (pt f 1) (pt f 2) d) -
          (gaussianListSum (bank.entries.map fun c => defect c.left + defect c.right) +
            sumFin (fun index : Fin pairing.pairs.length =>
              defect (contacts.entries.get index).contact.left +
                defect (contacts.entries.get index).contact.right)) :=
    (sumFin_congr fun f => (hFace f).1).trans
      (sumFin_triangleWedgeArea_eq_subdivided_defect polygon unique bank pairing emptyBoundary
        contacts originalContacts read pt d)
  have hFaceSum :
      normSq (sumFin fun f => dyadicTriangleBoundaryWedge (read f) (pt f 0) (pt f 1) (pt f 2) d) ≤
        (closed.2.val.attachment.triangles.length : Rational) ^ 2 * t :=
    normSq_sumFin_le _ t fun f => (hFace f).2
  have hIntSum :
      normSq (gaussianListSum (bank.entries.map fun c => defect c.left + defect c.right)) ≤
        (bank.entries.length : Rational) ^ 2 * t := by
    have hRaw := normSq_gaussianListSum_le (bank.entries.map fun c => defect c.left + defect c.right) t fun x hx => by
      rcases Data.List.Map.mem_map.mp hx with ⟨c, hc, rfl⟩
      exact hContact c (sourceContacts_cyclic polygon.patch.assembly c (bank.entries_eq ▸ hc))
    have hLen : (bank.entries.map fun c => defect c.left + defect c.right).length = bank.entries.length :=
      Data.List.Map.length_map _ _
    exact hRaw.trans_eq (congrArg (fun n : Nat => (n : Rational) ^ 2 * t) hLen)
  have hExpSum :
      normSq (sumFin fun index : Fin pairing.pairs.length =>
        defect (contacts.entries.get index).contact.left +
          defect (contacts.entries.get index).contact.right) ≤
        (pairing.pairs.length : Rational) ^ 2 * t :=
    normSq_sumFin_le _ t fun idx =>
      hContact (contacts.entries.get idx).contact
        (Eq.mpr (congrArg (fun b : BoundaryContactBank polygon.patch.cut pairing =>
          (b.entries.get idx).contact.left.last = cyclicSuccessor (by decide) (b.entries.get idx).contact.left.first ∧
          (b.entries.get idx).contact.right.last = cyclicSuccessor (by decide) (b.entries.get idx).contact.right.first)
          originalContacts) (BoundaryContactBank.build_cyclic polygon.patch.cut pairing idx))
  have hCombine :
      normSq (sumFin (fun f => dyadicTriangleBoundaryWedge (read f) (pt f 0) (pt f 1) (pt f 2) d) -
          (gaussianListSum (bank.entries.map fun c => defect c.left + defect c.right) +
            sumFin (fun index : Fin pairing.pairs.length =>
              defect (contacts.entries.get index).contact.left +
                defect (contacts.entries.get index).contact.right))) ≤
        2 * ((closed.2.val.attachment.triangles.length : Rational) ^ 2 * t) +
          4 * ((bank.entries.length : Rational) ^ 2 * t) +
          4 * ((pairing.pairs.length : Rational) ^ 2 * t) :=
    (normSq_sub_add_le _ _ _).trans
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct hFaceSum (by decide))
          (Arithmetic.mul_le_mul_of_nonneg_left_direct hIntSum (by decide)))
        (Arithmetic.mul_le_mul_of_nonneg_left_direct hExpSum (by decide)))
  exact (congrArg normSq hSumEq).trans_lt (hCombine.trans_lt hBudget)

end PureBudget

end Purelib.Curves.Superelliptic.Periods.HigherDegree
