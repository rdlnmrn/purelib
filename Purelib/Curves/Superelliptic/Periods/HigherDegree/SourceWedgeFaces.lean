module

import Purelib.Curves.Superelliptic.Periods.HigherDegree.CapFaceWedge
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.CapWedgeDepths
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.DiskWedge
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OrdinaryWedge
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.PatchEdgeSplit
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive
public import Purelib.Topology.Surface.DiskClosure
public import Purelib.Topology.Surface.DiskClosure.Rim.Contacts
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Integration.Polynomial.Gaussian.Pullback.SubdividedWedge
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.CapContactPreimage
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.SourceEdges.Contact
import Purelib.Topology.Surface.DiskClosure.DirectedSides
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.FaceReadback
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Generic attachment face/contact splitters and per-region face wedge readbacks -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_add_le_two normSq_sub_le_two)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive
  (dyadicEdgeWedge dyadicTriangleBoundaryWedge)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Topology.Polygon.Stokes
  (EdgeReordering OrientedEdge OrientedTriangle PrimitivePoint Triangulation
    triangleEdgeOccurrences triangleWedgeArea)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk DiskClosure Indexed)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Boundary.BoundaryContactSources (BoundaryContactBank)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank SourceContact SourceEdge)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes PuncturedFaces)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FixedSlopeTables rowTriangles)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors VertexBank)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels LeafPrimitives)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
open BranchOverlaps.ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (FaceQuery)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid.ComponentPoint (ChartParameter)

section GenericAttach

/-- Pick three corner values `(a, b, c)` indexed by `Fin 3` without `match` compilation in large telescopes. -/
@[expose] public def tripleCorner {α : Type} (a b c : α) : Fin 3 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- Read a face-indexed function across an attached `FamilyPreparation` via `decode` (opaque to clients). -/
public def attachFaceFun {α : Type} {original target sourceCount count : Nat}
    {source : Triangulation original sourceCount} {vertex : Fin original → Fin target}
    {selected remaining : List (List (OrientedEdge original))}
    {triangles : Fin count → List (OrientedTriangle target)}
    (family : FamilyPreparation source vertex selected remaining count triangles)
    (ord : Fin sourceCount → α)
    (app : (row : Fin count) → Fin (triangles row).length → α)
    (face : Fin family.attachment.triangles.length) : α :=
  Sum.elim ord (fun pos => app pos.1 (Fin.cast (family.size_eq pos.1) pos.2))
    (FamilyPreparation.decode sourceCount count family face)

/-- `attachFaceFun` reads back `ord` on embedded ordinary faces. -/
public theorem attachFaceFun_ordinary {α : Type} {original target sourceCount count : Nat}
    {source : Triangulation original sourceCount} {vertex : Fin original → Fin target}
    {selected remaining : List (List (OrientedEdge original))}
    {triangles : Fin count → List (OrientedTriangle target)}
    (family : FamilyPreparation source vertex selected remaining count triangles)
    (ord : Fin sourceCount → α)
    (app : (row : Fin count) → Fin (triangles row).length → α)
    (index : Fin sourceCount) :
    attachFaceFun family ord app (FamilyPreparation.sourceIndex sourceCount count family index) = ord index :=
  let read (pos : Fin.Family.Coordinate count family.sizes) := app pos.1 (Fin.cast (family.size_eq pos.1) pos.2)
  congrArg (Sum.elim ord read) (FamilyPreparation.decode_sourceIndex sourceCount count family index)

/-- `attachFaceFun` reads back `app row` on embedded appended faces. -/
public theorem attachFaceFun_cap {α : Type} {original target sourceCount count : Nat}
    {source : Triangulation original sourceCount} {vertex : Fin original → Fin target}
    {selected remaining : List (List (OrientedEdge original))}
    {triangles : Fin count → List (OrientedTriangle target)}
    (family : FamilyPreparation source vertex selected remaining count triangles)
    (ord : Fin sourceCount → α)
    (app : (row : Fin count) → Fin (triangles row).length → α)
    (row : Fin count) (index : Fin (triangles row).length) :
    attachFaceFun family ord app
      (FamilyPreparation.capIndex sourceCount count family row (Fin.cast (family.size_eq row).symm index)) =
      app row index := by
  let position := Fin.cast (family.size_eq row).symm index
  let read (pos : Fin.Family.Coordinate count family.sizes) := app pos.1 (Fin.cast (family.size_eq pos.1) pos.2)
  have native : Fin.cast (family.size_eq row) position = index := Fin.ext rfl
  exact (congrArg (Sum.elim ord read)
    (FamilyPreparation.decode_capIndex sourceCount count family row position)).trans (congrArg (app row) native)

/-- `closed.rimSource c p` equals the embedded disk source edge `(c, (face, 1, 2))` (zero superelliptic binders). -/
public theorem rimSource_eq_embedSource {original sourceCount count : Nat}
    {source : Triangulation original sourceCount}
    {word : Fin count → List (OrientedEdge original)}
    (closed : DiskClosure source word)
    (c : Fin count) (p : Fin (word c).length) :
    closed.rimSource c p =
      closed.2.val.embedSource (.inr ⟨c, ⟨Fin.cast (closed.1.get c).word_length.symm p, 1, 2⟩⟩) :=
  rfl

/-- Readback of a disk rim edge's `dyadicDefectOf` into `dyadicEdgeWedge` (zero superelliptic binders). -/
public theorem diskDefect_rim_eq {original count : Nat} {component : Fin count}
    {word : List (OrientedEdge original)} (disk : Disk component word)
    (center : Canonical) (rimPt : Fin disk.1.length → Canonical)
    (pair : Canonical → PrimitivePoint) (p : Fin word.length) (d : Nat) :
    let diskRead (_ : Fin disk.1.length) : Canonical → PrimitivePoint := pair
    let diskPt (face : Fin disk.1.length) : Fin 3 → Canonical :=
      let pos := Fin.cast disk.word_length face
      let next := Fin.cast disk.word_length.symm (cyclicSuccessor ((Nat.zero_le pos.val).trans_lt pos.isLt) pos)
      tripleCorner center (rimPt next) (rimPt face)
    let next := cyclicSuccessor ((Nat.zero_le p.val).trans_lt p.isLt) p
    let face := Fin.cast disk.word_length.symm p
    let nextFace := Fin.cast disk.word_length.symm next
    dyadicDefectOf diskRead diskPt d ⟨face, 1, 2⟩ =
      dyadicEdgeWedge (fun z => (pair z).sub (pair (rimPt nextFace))) (rimPt nextFace) (rimPt face) d := by
  intro diskRead diskPt next face nextFace
  exact dyadicDefectOf_eq diskRead diskPt d ⟨face, 1, 2⟩

/-- Zero-binder congruence of `dyadicEdgeWedge` in its polynomial pair and endpoints. -/
public theorem dyadicEdgeWedge_pair_congr {pL1 pL2 pR1 pR2 : CoefficientPolynomial}
    {a1 a2 b1 b2 : Canonical} (hL : pL1 = pL2) (hR : pR1 = pR2) (ha : a1 = a2) (hb : b1 = b2) (d : Nat) :
    dyadicEdgeWedge (fun z => (⟨pL1.eval z, pR1.eval z⟩ : PrimitivePoint).sub ⟨pL1.eval a1, pR1.eval a1⟩)
        a1 b1 d =
      dyadicEdgeWedge (fun z => (⟨pL2.eval z, pR2.eval z⟩ : PrimitivePoint).sub ⟨pL2.eval a2, pR2.eval a2⟩)
        a2 b2 d := by
  cases hL
  cases hR
  cases ha
  cases hb
  rfl

/-- Zero-binder congruence of `dyadicDefectOf` in the `read` and `cornerPt` values at `se.source`. -/
private theorem dyadicDefectOf_eq_of_face {n1 n2 : Nat}
    {read1 : Fin n1 → Canonical → PrimitivePoint} {pt1 : Fin n1 → Fin 3 → Canonical}
    {read2 : Fin n2 → Canonical → PrimitivePoint} {pt2 : Fin n2 → Fin 3 → Canonical}
    {f1 : Fin n1} {f2 : Fin n2} {s t : Fin 3} (d : Nat)
    (hRead : read1 f1 = read2 f2) (hPt : pt1 f1 = pt2 f2) :
    dyadicDefectOf read1 pt1 d ⟨f1, s, t⟩ = dyadicDefectOf read2 pt2 d ⟨f2, s, t⟩ := by
  rw [dyadicDefectOf_eq, dyadicDefectOf_eq]
  dsimp only
  rw [hRead, hPt]

/-- `dyadicDefectOf` commutes with `attachFaceFun` on ordinary source edges. -/
public theorem dyadicDefectOf_attachSource {original target sourceCount count : Nat}
    {source : Triangulation original sourceCount} {vertex : Fin original → Fin target}
    {selected remaining : List (List (OrientedEdge original))}
    {triangles : Fin count → List (OrientedTriangle target)}
    (family : FamilyPreparation source vertex selected remaining count triangles)
    (ordRead : Fin sourceCount → Canonical → PrimitivePoint)
    (appRead : (row : Fin count) → Fin (triangles row).length → Canonical → PrimitivePoint)
    (ordPt : Fin sourceCount → Fin 3 → Canonical)
    (appPt : (row : Fin count) → Fin (triangles row).length → Fin 3 → Canonical)
    (d : Nat) (edge : SourceEdge sourceCount) :
    dyadicDefectOf (attachFaceFun family ordRead appRead) (attachFaceFun family ordPt appPt) d
      (family.attachSource edge) = dyadicDefectOf ordRead ordPt d edge :=
  dyadicDefectOf_eq_of_face d
    (attachFaceFun_ordinary family ordRead appRead edge.source)
    (attachFaceFun_ordinary family ordPt appPt edge.source)

/-- `dyadicDefectOf` commutes with `attachFaceFun` on appended row source edges. -/
public theorem dyadicDefectOf_embedCap {original target sourceCount count : Nat}
    {source : Triangulation original sourceCount} {vertex : Fin original → Fin target}
    {selected remaining : List (List (OrientedEdge original))}
    {triangles : Fin count → List (OrientedTriangle target)}
    (family : FamilyPreparation source vertex selected remaining count triangles)
    (ordRead : Fin sourceCount → Canonical → PrimitivePoint)
    (appRead : (row : Fin count) → Fin (triangles row).length → Canonical → PrimitivePoint)
    (ordPt : Fin sourceCount → Fin 3 → Canonical)
    (appPt : (row : Fin count) → Fin (triangles row).length → Fin 3 → Canonical)
    (d : Nat) (row : Fin count) (edge : SourceEdge (triangles row).length) :
    dyadicDefectOf (attachFaceFun family ordRead appRead) (attachFaceFun family ordPt appPt) d
      (family.embedSource (.inr ⟨row, edge⟩)) = dyadicDefectOf (appRead row) (appPt row) d edge :=
  dyadicDefectOf_eq_of_face d
    (attachFaceFun_cap family ordRead appRead row edge.source)
    (attachFaceFun_cap family ordPt appPt row edge.source)

/-- Zero-binder symmetry of `normSq (a + b)`. -/
public theorem normSq_add_comm_wedge (a b : Canonical) : normSq (a + b) = normSq (b + a) :=
  congrArg normSq (Gaussian.Basic.add_comm a b)

/-- Zero-binder transfer of `normSq x ≤ target` across `x = y`. -/
public theorem normSq_le_of_eq_wedge {x y : Canonical} {target : Rational} (hEq : x = y)
    (hB : normSq y ≤ target) : normSq x ≤ target := by
  cases hEq
  exact hB

/-- Zero-binder transfer of `normSq (a + b) ≤ target` from equal summands. -/
public theorem normSq_add_le_of_eq {a b c d : Canonical} {target : Rational}
    (h1 : a = c) (h2 : b = d) (hB : normSq (c + d) ≤ target) : normSq (a + b) ≤ target :=
  normSq_le_of_eq_wedge (congrArg₂ (· + ·) h1 h2) hB

/-- Zero-binder transfer of `normSq (a + b) ≤ target` from swapped equal summands. -/
public theorem normSq_add_le_of_eq_swap {a b c d : Canonical} {target : Rational}
    (h1 : b = c) (h2 : a = d) (hB : normSq (c + d) ≤ target) : normSq (a + b) ≤ target :=
  (normSq_add_comm_wedge a b).trans_le (normSq_le_of_eq_wedge (congrArg₂ (· + ·) h1 h2) hB)

/-- Zero-binder transfer of `normSq a ≤ target` from `a = 0` and `0 < target`. -/
public theorem normSq_le_of_eq_zero {a : Canonical} {target : Rational} (h0 : a = 0)
    (hPos : 0 < target) : normSq a ≤ target :=
  (congrArg normSq h0).trans_le (normSq_zero.trans_le hPos.le)

/-- Zero-binder three-term norm-squared triangle bound for `PatchEdgeSplit`. -/
public theorem normSq_sub_add_le (a b c : Canonical) :
    normSq (a - (b + c)) ≤ 2 * normSq a + 4 * normSq b + 4 * normSq c := by
  have h1 := normSq_sub_le_two a (b + c)
  have h2 := normSq_add_le_two b c
  have h3 := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (Basic.le_refl (normSq a)) h2) (by decide : (0 : Rational) ≤ 2)
  exact (h1.trans h3).trans_eq (by ring1)

/-- Zero-binder face wedge claim lifted through one `FamilyPreparation.decode`. -/
public theorem attachFace_wedge_of_native {original target sourceCount count : Nat}
    {source : Triangulation original sourceCount} {vertex : Fin original → Fin target}
    {selected remaining : List (List (OrientedEdge original))}
    {triangles : Fin count → List (OrientedTriangle target)}
    (family : FamilyPreparation source vertex selected remaining count triangles)
    (ordL ordR : Fin sourceCount → PrimitiveValues 3)
    (appL appR : (row : Fin count) → Fin (triangles row).length → PrimitiveValues 3)
    (ordRead : Fin sourceCount → Canonical → PrimitivePoint)
    (appRead : (row : Fin count) → Fin (triangles row).length → Canonical → PrimitivePoint)
    (ordPt : Fin sourceCount → Fin 3 → Canonical)
    (appPt : (row : Fin count) → Fin (triangles row).length → Fin 3 → Canonical)
    (d : Nat) (targetVal : Rational)
    (hOrd : ∀ i : Fin sourceCount,
      triangleWedgeArea ⟨ordL i 0, ordR i 0⟩ ⟨ordL i 1, ordR i 1⟩ ⟨ordL i 2, ordR i 2⟩ =
        triangleWedgeArea (ordRead i (ordPt i 0)) (ordRead i (ordPt i 1)) (ordRead i (ordPt i 2)) ∧
      normSq (dyadicTriangleBoundaryWedge (ordRead i) (ordPt i 0) (ordPt i 1) (ordPt i 2) d) ≤ targetVal)
    (hApp : ∀ (r : Fin count) (i : Fin (triangles r).length),
      triangleWedgeArea ⟨appL r i 0, appR r i 0⟩ ⟨appL r i 1, appR r i 1⟩ ⟨appL r i 2, appR r i 2⟩ =
        triangleWedgeArea (appRead r i (appPt r i 0)) (appRead r i (appPt r i 1)) (appRead r i (appPt r i 2)) ∧
      normSq (dyadicTriangleBoundaryWedge (appRead r i) (appPt r i 0) (appPt r i 1) (appPt r i 2) d) ≤ targetVal)
    (f : Fin family.attachment.triangles.length) :
    let valL := family.cornerValues ordL appL
    let valR := family.cornerValues ordR appR
    let read := attachFaceFun family ordRead appRead
    let pt := attachFaceFun family ordPt appPt
    triangleWedgeArea ⟨valL f 0, valR f 0⟩ ⟨valL f 1, valR f 1⟩ ⟨valL f 2, valR f 2⟩ =
      triangleWedgeArea (read f (pt f 0)) (read f (pt f 1)) (read f (pt f 2)) ∧
    normSq (dyadicTriangleBoundaryWedge (read f) (pt f 0) (pt f 1) (pt f 2) d) ≤ targetVal := by
  intro valL valR read pt
  let encode := Sum.elim (FamilyPreparation.sourceIndex sourceCount count family)
    (fun pos : Fin.Family.Coordinate count family.sizes =>
      FamilyPreparation.capIndex sourceCount count family pos.1 pos.2)
  cases hDec : FamilyPreparation.decode sourceCount count family f with
  | inl idx =>
    have hF : f = FamilyPreparation.sourceIndex sourceCount count family idx :=
      (FamilyPreparation.index_of_decode family f).symm.trans (congrArg encode hDec)
    rw [hF]
    have hVL := family.cornerValues_ordinary ordL appL idx
    have hVR := family.cornerValues_ordinary ordR appR idx
    have hR := attachFaceFun_ordinary family ordRead appRead idx
    have hP := attachFaceFun_ordinary family ordPt appPt idx
    dsimp only [valL, valR, read, pt]
    rw [hVL, hVR, hR, hP]
    exact hOrd idx
  | inr pos =>
    let loc := Fin.cast (family.size_eq pos.1) pos.2
    have hPosEq : Fin.cast (family.size_eq pos.1).symm loc = pos.2 := Fin.ext rfl
    have hF : f = FamilyPreparation.capIndex sourceCount count family pos.1
        (Fin.cast (family.size_eq pos.1).symm loc) :=
      ((FamilyPreparation.index_of_decode family f).symm.trans (congrArg encode hDec)).trans
        (congrArg (FamilyPreparation.capIndex sourceCount count family pos.1) hPosEq.symm)
    rw [hF]
    have hVL := family.cornerValues_cap ordL appL pos.1 loc
    have hVR := family.cornerValues_cap ordR appR pos.1 loc
    have hR := attachFaceFun_cap family ordRead appRead pos.1 loc
    have hP := attachFaceFun_cap family ordPt appPt pos.1 loc
    dsimp only [valL, valR, read, pt]
    rw [hVL, hVR, hR, hP]
    exact hApp pos.1 loc

/-- Pure topological double-attachment face wedge lift (ordinary + cap + disk → closed surface). -/
public theorem closedAttach_wedge_of_native
    {vertices finiteVertices sourceCount capCount diskCount : Nat}
    {surface : Triangulation vertices sourceCount} {embed : Fin vertices → Fin finiteVertices}
    {selected remaining : List (List (OrientedEdge vertices))}
    {triangles : Fin capCount → List (OrientedTriangle finiteVertices)}
    (finite : FamilyPreparation surface embed selected remaining capCount triangles)
    {words : Fin diskCount → List (OrientedEdge finiteVertices)}
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    (ordL ordR : Fin sourceCount → PrimitiveValues 3)
    (capL capR : (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (diskL diskR : (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3)
    (ordRead : Fin sourceCount → Canonical → PrimitivePoint)
    (capRead : (row : Fin capCount) → Fin (triangles row).length → Canonical → PrimitivePoint)
    (diskRead : (row : Fin diskCount) → Fin (closed.1.get row).1.length → Canonical → PrimitivePoint)
    (ordPt : Fin sourceCount → Fin 3 → Canonical)
    (capPt : (row : Fin capCount) → Fin (triangles row).length → Fin 3 → Canonical)
    (diskPt : (row : Fin diskCount) → Fin (closed.1.get row).1.length → Fin 3 → Canonical)
    (d : Nat) (targetVal : Rational)
    (hOrd : ∀ i : Fin sourceCount,
      triangleWedgeArea ⟨ordL i 0, ordR i 0⟩ ⟨ordL i 1, ordR i 1⟩ ⟨ordL i 2, ordR i 2⟩ =
        triangleWedgeArea (ordRead i (ordPt i 0)) (ordRead i (ordPt i 1)) (ordRead i (ordPt i 2)) ∧
      normSq (dyadicTriangleBoundaryWedge (ordRead i) (ordPt i 0) (ordPt i 1) (ordPt i 2) d) ≤ targetVal)
    (hCap : ∀ (r : Fin capCount) (i : Fin (triangles r).length),
      triangleWedgeArea ⟨capL r i 0, capR r i 0⟩ ⟨capL r i 1, capR r i 1⟩ ⟨capL r i 2, capR r i 2⟩ =
        triangleWedgeArea (capRead r i (capPt r i 0)) (capRead r i (capPt r i 1)) (capRead r i (capPt r i 2)) ∧
      normSq (dyadicTriangleBoundaryWedge (capRead r i) (capPt r i 0) (capPt r i 1) (capPt r i 2) d) ≤ targetVal)
    (hDisk : ∀ (c : Fin diskCount) (i : Fin (closed.1.get c).1.length),
      triangleWedgeArea ⟨diskL c i 0, diskR c i 0⟩ ⟨diskL c i 1, diskR c i 1⟩ ⟨diskL c i 2, diskR c i 2⟩ =
        triangleWedgeArea (diskRead c i (diskPt c i 0)) (diskRead c i (diskPt c i 1)) (diskRead c i (diskPt c i 2)) ∧
      normSq (dyadicTriangleBoundaryWedge (diskRead c i) (diskPt c i 0) (diskPt c i 1) (diskPt c i 2) d) ≤ targetVal)
    (f : Fin closed.2.val.attachment.triangles.length) :
    let valL := closed.2.val.cornerValues (finite.cornerValues ordL capL) diskL
    let valR := closed.2.val.cornerValues (finite.cornerValues ordR capR) diskR
    let read := attachFaceFun closed.2.val (attachFaceFun finite ordRead capRead) diskRead
    let pt := attachFaceFun closed.2.val (attachFaceFun finite ordPt capPt) diskPt
    triangleWedgeArea ⟨valL f 0, valR f 0⟩ ⟨valL f 1, valR f 1⟩ ⟨valL f 2, valR f 2⟩ =
      triangleWedgeArea (read f (pt f 0)) (read f (pt f 1)) (read f (pt f 2)) ∧
    normSq (dyadicTriangleBoundaryWedge (read f) (pt f 0) (pt f 1) (pt f 2) d) ≤ targetVal :=
  attachFace_wedge_of_native closed.2.val (finite.cornerValues ordL capL) (finite.cornerValues ordR capR)
    diskL diskR (attachFaceFun finite ordRead capRead) diskRead (attachFaceFun finite ordPt capPt) diskPt d targetVal
    (attachFace_wedge_of_native finite ordL ordR capL capR ordRead capRead ordPt capPt d targetVal hOrd hCap)
    hDisk f

/-- Pure topological double-attachment cyclic contact splitter across all five chart-boundary classes. -/
public theorem closedAttach_contact_defect_le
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
    (ordRead : Fin sourceCount → Canonical → PrimitivePoint)
    (capRead : (row : Fin capCount) → Fin (triangles row).length → Canonical → PrimitivePoint)
    (diskRead : (row : Fin diskCount) → Fin (closed.1.get row).1.length → Canonical → PrimitivePoint)
    (ordPt : Fin sourceCount → Fin 3 → Canonical)
    (capPt : (row : Fin capCount) → Fin (triangles row).length → Fin 3 → Canonical)
    (diskPt : (row : Fin diskCount) → Fin (closed.1.get row).1.length → Fin 3 → Canonical)
    (d : Nat) (targetVal : Rational)
    (hOrdOrd : ∀ (c : SourceContact surface.faces),
      c.left.last = cyclicSuccessor (by decide) c.left.first ∧
        c.right.last = cyclicSuccessor (by decide) c.right.first →
      normSq (dyadicDefectOf ordRead ordPt d c.left + dyadicDefectOf ordRead ordPt d c.right) ≤ targetVal)
    (hCapCap : ∀ (c : SourceContact finite.attachment.indexed.faces),
      sourceCount ≤ c.left.source.val → sourceCount ≤ c.right.source.val →
      c.left.last = cyclicSuccessor (by decide) c.left.first ∧
        c.right.last = cyclicSuccessor (by decide) c.right.first →
      ∃ (row : Fin capCount) (e1 e2 : SourceEdge (triangles row).length),
        c.left = finite.embedSource (.inr ⟨row, e1⟩) ∧
        c.right = finite.embedSource (.inr ⟨row, e2⟩) ∧
        normSq (dyadicDefectOf (capRead row) (capPt row) d e1 +
          dyadicDefectOf (capRead row) (capPt row) d e2) ≤ targetVal)
    (hOrdCap : ∀ (c : SourceContact finite.attachment.indexed.faces),
      c.left.source.val < sourceCount → sourceCount ≤ c.right.source.val →
      c.left.last = cyclicSuccessor (by decide) c.left.first ∧
        c.right.last = cyclicSuccessor (by decide) c.right.first →
      ∃ (ordE : SourceEdge sourceCount) (row : Fin capCount) (capE : SourceEdge (triangles row).length),
        c.left = finite.attachSource ordE ∧
        c.right = finite.embedSource (.inr ⟨row, capE⟩) ∧
        normSq (dyadicDefectOf ordRead ordPt d ordE +
          dyadicDefectOf (capRead row) (capPt row) d capE) ≤ targetVal)
    (hDiskDisk : ∀ (row : Fin diskCount) (c : SourceContact (closed.1.get row).2.val.triangulation.faces),
      normSq (dyadicDefectOf (diskRead row) (diskPt row) d c.left +
        dyadicDefectOf (diskRead row) (diskPt row) d c.right) ≤ targetVal)
    (hMixedRim : ∀ (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces),
      contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
        contact.right.last = cyclicSuccessor (by decide) contact.right.first →
      ∀ (finSide diskSide : SourceEdge closed.2.val.attachment.triangles.length),
        (finSide = contact.left ∧ diskSide = contact.right) ∨
          (finSide = contact.right ∧ diskSide = contact.left) →
        finSide.source.val < finite.attachment.triangles.length →
        finite.attachment.triangles.length ≤ diskSide.source.val →
        ∃ (ordE : SourceEdge sourceCount) (row : Fin diskCount) (diskE : SourceEdge (closed.1.get row).1.length),
          finSide = closed.2.val.attachSource (finite.attachSource ordE) ∧
          diskSide = closed.2.val.embedSource (.inr ⟨row, diskE⟩) ∧
          normSq (dyadicDefectOf ordRead ordPt d ordE +
            dyadicDefectOf (diskRead row) (diskPt row) d diskE) ≤ targetVal)
    (contact : SourceContact closed.2.val.attachment.indexed.triangulation.faces)
    (cyclic : contact.left.last = cyclicSuccessor (by decide) contact.left.first ∧
      contact.right.last = cyclicSuccessor (by decide) contact.right.first) :
    let read := attachFaceFun closed.2.val (attachFaceFun finite ordRead capRead) diskRead
    let pt := attachFaceFun closed.2.val (attachFaceFun finite ordPt capPt) diskPt
    let defect := dyadicDefectOf read pt d
    normSq (defect contact.left + defect contact.right) ≤ targetVal := by
  intro read pt defect
  let finRead := attachFaceFun finite ordRead capRead
  let finPt := attachFaceFun finite ordPt capPt
  let finDefect := dyadicDefectOf finRead finPt d
  let ordDefect := dyadicDefectOf ordRead ordPt d
  let diskDefect (c : Fin diskCount) := dyadicDefectOf (diskRead c) (diskPt c) d
  have hFinEdge (e : SourceEdge finite.attachment.triangles.length) :
      defect (closed.2.val.attachSource e) = finDefect e :=
    dyadicDefectOf_attachSource closed.2.val finRead diskRead finPt diskPt d e
  have hOrdEdge (e : SourceEdge sourceCount) :
      finDefect (finite.attachSource e) = ordDefect e :=
    dyadicDefectOf_attachSource finite ordRead capRead ordPt capPt d e
  have hDiskEdge (c : Fin diskCount) (e : SourceEdge (closed.1.get c).1.length) :
      defect (closed.2.val.embedSource (.inr ⟨c, e⟩)) = diskDefect c e :=
    dyadicDefectOf_embedCap closed.2.val finRead diskRead finPt diskPt d c e
  let finCount := finite.attachment.triangles.length
  rcases Nat.lt_or_ge contact.left.source.val finCount with hL | hL
  · rcases Nat.lt_or_ge contact.right.source.val finCount with hR | hR
    · have hClosedInj : Function.Injective (Fin.castAdd diskCount :
          Fin finiteVertices → Fin (finiteVertices + diskCount)) :=
        fun _ _ eq => Fin.ext (congrArg (fun idx : Fin (finiteVertices + diskCount) => idx.val) eq)
      let actual := contact.onFaces closed.2.val.attachment.indexed.triangulation_faces
      let pre := closed.2.val.ordinaryContactPreimage (fun row => (closed.1.get row).2.val) hClosedInj actual hL hR
      have hPreCyc := closed.2.val.ordinaryContactPreimage_cyclic (fun row => (closed.1.get row).2.val) hClosedInj
        actual hL hR cyclic.1 cyclic.2
      have hPreSrcs := closed.2.val.attachContact_sources (fun row => (closed.1.get row).2.val) pre.val
      have hPreL : closed.2.val.attachSource pre.val.left = contact.left :=
        (congrArg Prod.fst hPreSrcs).symm.trans (congrArg SourceContact.left pre.property)
      have hPreR : closed.2.val.attachSource pre.val.right = contact.right :=
        (congrArg Prod.snd hPreSrcs).symm.trans (congrArg SourceContact.right pre.property)
      refine normSq_add_le_of_eq
        ((congrArg defect hPreL).symm.trans (hFinEdge pre.val.left))
        ((congrArg defect hPreR).symm.trans (hFinEdge pre.val.right)) ?_
      let finC := pre.val.onFaces finite.attachment.indexed.triangulation_faces
      change normSq (finDefect finC.left + finDefect finC.right) ≤ targetVal
      rcases Nat.lt_or_ge finC.left.source.val sourceCount with hOL | hOL
      · rcases Nat.lt_or_ge finC.right.source.val sourceCount with hOR | hOR
        · let ordPre := finite.ordinaryContactPreimage capIndexed embedInj finC hOL hOR
          have hOrdCyc := finite.ordinaryContactPreimage_cyclic capIndexed embedInj finC hOL hOR hPreCyc.1 hPreCyc.2
          have hSrcs := finite.attachContact_sources capIndexed ordPre.val
          have hLeftEq : finite.attachSource ordPre.val.left = finC.left :=
            (congrArg Prod.fst hSrcs).symm.trans (congrArg SourceContact.left ordPre.property)
          have hRightEq : finite.attachSource ordPre.val.right = finC.right :=
            (congrArg Prod.snd hSrcs).symm.trans (congrArg SourceContact.right ordPre.property)
          exact normSq_add_le_of_eq
            ((congrArg finDefect hLeftEq).symm.trans (hOrdEdge ordPre.val.left))
            ((congrArg finDefect hRightEq).symm.trans (hOrdEdge ordPre.val.right))
            (hOrdOrd ordPre.val hOrdCyc)
        · rcases hOrdCap finC hOL hOR hPreCyc with ⟨ordE, row, capE, hL1, hR1, hBnd⟩
          exact normSq_add_le_of_eq
            ((congrArg finDefect hL1).trans (hOrdEdge ordE))
            ((congrArg finDefect hR1).trans (dyadicDefectOf_embedCap finite ordRead capRead ordPt capPt d row capE))
            hBnd
      · rcases Nat.lt_or_ge finC.right.source.val sourceCount with hOR | hOR
        · let swapped : SourceContact finite.attachment.indexed.faces :=
            ⟨finC.right, finC.left,
              (OrientedEdge.reverse_reverse _).symm.trans (congrArg OrientedEdge.reverse finC.opposite.symm)⟩
          rcases hOrdCap swapped hOR hOL ⟨hPreCyc.2, hPreCyc.1⟩ with ⟨ordE, row, capE, hL1, hR1, hBnd⟩
          exact (normSq_add_comm_wedge _ _).trans_le
            (normSq_add_le_of_eq
              ((congrArg finDefect hL1).trans (hOrdEdge ordE))
              ((congrArg finDefect hR1).trans (dyadicDefectOf_embedCap finite ordRead capRead ordPt capPt d row capE))
              hBnd)
        · rcases hCapCap finC hOL hOR hPreCyc with ⟨row, e1, e2, hL1, hR1, hBnd⟩
          exact normSq_add_le_of_eq
            ((congrArg finDefect hL1).trans (dyadicDefectOf_embedCap finite ordRead capRead ordPt capPt d row e1))
            ((congrArg finDefect hR1).trans (dyadicDefectOf_embedCap finite ordRead capRead ordPt capPt d row e2))
            hBnd
    · rcases hMixedRim contact cyclic contact.left contact.right (Or.inl ⟨rfl, rfl⟩) hL hR with
        ⟨ordE, row, diskE, hF1, hD1, hBnd⟩
      exact normSq_add_le_of_eq
        ((congrArg defect hF1).trans ((hFinEdge (finite.attachSource ordE)).trans (hOrdEdge ordE)))
        ((congrArg defect hD1).trans (hDiskEdge row diskE))
        hBnd
  · rcases Nat.lt_or_ge contact.right.source.val finCount with hR | hR
    · rcases hMixedRim contact cyclic contact.right contact.left (Or.inr ⟨rfl, rfl⟩) hR hL with
        ⟨ordE, row, diskE, hF1, hD1, hBnd⟩
      exact normSq_add_le_of_eq_swap
        ((congrArg defect hF1).trans ((hFinEdge (finite.attachSource ordE)).trans (hOrdEdge ordE)))
        ((congrArg defect hD1).trans (hDiskEdge row diskE))
        hBnd
    · have hSameDisk := closed.appendedContact_same_disk frameReord noRev contact hL hR cyclic
      let c := (closed.2.val.readAppendedSource contact.left hL).val.1
      let actual := contact.onFaces closed.2.val.attachment.indexed.triangulation_faces
      let diskPre := closed.2.val.capContactPreimage (fun row => (closed.1.get row).2.val) actual hL hR hSameDisk
      let projected := diskPre.val.onFaces (fun fa => ((closed.1.get c).2.val.triangulation_faces fa).symm)
      exact normSq_add_le_of_eq
        ((congrArg defect diskPre.property.1).symm.trans (hDiskEdge c diskPre.val.left))
        ((congrArg defect diskPre.property.2).symm.trans (hDiskEdge c diskPre.val.right))
        (hDiskDisk c projected)

/-- Zero-binder transfer of `triangleWedgeArea` and `dyadicTriangleBoundaryWedge` across equal polynomial pairs. -/
private theorem face_wedge_congr_poly {v0 v1 v2 : PrimitivePoint} {p0 p1 p2 : Canonical}
    {pL1 pL2 pR1 pR2 : CoefficientPolynomial} {d : Nat} {targetVal : Rational}
    (hL : pL1 = pL2) (hR : pR1 = pR2)
    (h : triangleWedgeArea v0 v1 v2 =
        triangleWedgeArea ⟨pL2.eval p0, pR2.eval p0⟩ ⟨pL2.eval p1, pR2.eval p1⟩ ⟨pL2.eval p2, pR2.eval p2⟩ ∧
      normSq (dyadicTriangleBoundaryWedge (fun w => ⟨pL2.eval w, pR2.eval w⟩) p0 p1 p2 d) ≤ targetVal) :
    triangleWedgeArea v0 v1 v2 =
      triangleWedgeArea ⟨pL1.eval p0, pR1.eval p0⟩ ⟨pL1.eval p1, pR1.eval p1⟩ ⟨pL1.eval p2, pR1.eval p2⟩ ∧
    normSq (dyadicTriangleBoundaryWedge (fun w => ⟨pL1.eval w, pR1.eval w⟩) p0 p1 p2 d) ≤ targetVal := by
  cases hL
  cases hR
  exact h

/-- Zero-binder transfer of `triangleWedgeArea` equality across equal corner values. -/
private theorem triangleWedgeArea_congr_corners {a0 a1 a2 b0 b1 b2 c0 c1 c2 : PrimitivePoint}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2)
    (h : triangleWedgeArea b0 b1 b2 = triangleWedgeArea c0 c1 c2) :
    triangleWedgeArea a0 a1 a2 = triangleWedgeArea c0 c1 c2 := by
  cases h0
  cases h1
  cases h2
  exact h

/-- Zero-`Collars` wrapper reading `diskFace_dyadicBoundary_le` directly with the disk's stored polynomials. -/
public theorem diskFace_dyadicBoundary_stored {sheets : Nat} {curve : Curve sheets}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (modelStage : Nat) (target : Rational) (targetPos : 0 < target)
    (chart : Fin products.components.components.length)
    {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}
    (disk : Disk component word)
    {firstRim : Fin word.length → ChartParameter (prepareReciprocals charts firstRows 3) chart}
    {lastRim : Fin word.length → ChartParameter (prepareReciprocals charts lastRows 3) chart}
    {obsStage : Nat}
    (left : (prepareReciprocals charts firstRows 3).DiskRimPreparation chart disk firstRim obsStage modelStage)
    (right : (prepareReciprocals charts lastRows 3).DiskRimPreparation chart disk lastRim obsStage modelStage)
    (samePrograms : ∀ pos, (lastRim pos).val = (firstRim pos).val)
    (d : Nat) (hDepth : diskFaceDepth charts firstRows lastRows modelStage target targetPos ≤ d)
    (face : Fin disk.1.length) :
    let pos := Fin.cast disk.word_length face
    let next := Fin.cast disk.word_length.symm (cyclicSuccessor ((Nat.zero_le pos.val).trans_lt pos.isLt) pos)
    let pt : Fin 3 → Canonical :=
      tripleCorner charts.site.val.center (left.2.1.val next).val (left.2.1.val face).val
    let pair (z : Canonical) : PrimitivePoint :=
      ⟨left.2.2.1.1.val.primitive.value.eval z, right.2.2.1.1.val.primitive.value.eval z⟩
    triangleWedgeArea ⟨left.2.2.2.val face 0, right.2.2.2.val face 0⟩
        ⟨left.2.2.2.val face 1, right.2.2.2.val face 1⟩
        ⟨left.2.2.2.val face 2, right.2.2.2.val face 2⟩ =
      triangleWedgeArea (pair (pt 0)) (pair (pt 1)) (pair (pt 2)) ∧
    normSq (dyadicTriangleBoundaryWedge pair (pt 0) (pt 1) (pt 2) d) ≤ target := by
  have hDisk := diskFace_dyadicBoundary_le charts firstRows lastRows modelStage target targetPos
    chart disk left right samePrograms d hDepth face
  have hModL : left.2.2.1.1.val.primitive.value =
      ((prepareReciprocals charts firstRows 3).prepareMixed chart modelStage).primitive.value :=
    congrArg (fun m : (prepareReciprocals charts firstRows 3).Mixed chart modelStage => m.primitive.value)
      left.2.2.1.1.property
  have hModR : right.2.2.1.1.val.primitive.value =
      ((prepareReciprocals charts lastRows 3).prepareMixed chart modelStage).primitive.value :=
    congrArg (fun m : (prepareReciprocals charts lastRows 3).Mixed chart modelStage => m.primitive.value)
      right.2.2.1.1.property
  exact face_wedge_congr_poly hModL hModR hDisk

end GenericAttach

section HostAndRegionReadback

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth}
  {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {coordinates : Coordinates refined}
  {savedPolynomial : CoefficientPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : InverseSources cells savedPolynomial constants ceiling}
  {current start stage : Nat}
  {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
  {firstRows : curve.RowPolynomials firstCoeffs}
  {lastRows : curve.RowPolynomials lastCoeffs}
  {models : LeafModels coordinates sources current start}

set_option cleanup.letToHave false in
/-- Ordinary `dyadicDefectOf` at `Coordinates.sourceOfHost` agrees with the host polynomial and mesh endpoints. -/
public theorem ordDefect_sourceOfHost
    (firstOrd : LeafPrimitives firstRows models stage)
    (lastOrd : LeafPrimitives lastRows models stage)
    (assembly : Incidence meshes)
    (cell : Fin faces.regulars.length)
    {edge : OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge) (d : Nat) :
    let ordRead (f : Fin assembly.count) (z : Canonical) : PrimitivePoint :=
      ⟨(firstOrd.facePolynomial assembly f).eval z, (lastOrd.facePolynomial assembly f).eval z⟩
    let ordPt (f : Fin assembly.count) (slot : Fin 3) : Canonical :=
      vertices.coordinate (corner (assembly.triangulation.faces f) slot)
    let oStart := (refined.mesh cell).vertices.coordinate host.edge.start
    let oEnd := (refined.mesh cell).vertices.coordinate host.edge.finish
    let pairO (z : Canonical) : PrimitivePoint :=
      ⟨(firstOrd.atHost cell host).primitive.value.eval z,
       (lastOrd.atHost cell host).primitive.value.eval z⟩
    dyadicDefectOf ordRead ordPt d (Coordinates.sourceOfHost refined assembly cell host) =
      dyadicEdgeWedge (fun z => (pairO z).sub (pairO oStart)) oStart oEnd d := by
  intro ordRead ordPt oStart oEnd pairO
  let se := Coordinates.sourceOfHost refined assembly cell host
  let pos := coordinates.hostPosition cell host
  have hEnc := Roots.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.encode_decode
    (refined.mesh cell) (coordinates.get cell) host.owner.position
  have hPolyL : firstOrd.facePolynomial assembly se.source = (firstOrd.atHost cell host).primitive.value :=
    (congrArg (fun idx => firstOrd.facePolynomial assembly (assembly.encode cell idx)) hEnc).symm.trans
      (firstOrd.facePolynomial_encode assembly cell pos)
  have hPolyR : lastOrd.facePolynomial assembly se.source = (lastOrd.atHost cell host).primitive.value :=
    (congrArg (fun idx => lastOrd.facePolynomial assembly (assembly.encode cell idx)) hEnc).symm.trans
      (lastOrd.facePolynomial_encode assembly cell pos)
  have hProj := Coordinates.sourceOfHost_project refined assembly cell host
  have hStart : ordPt se.source se.first = oStart :=
    (congrArg (fun e : OrientedEdge vertices.count => vertices.coordinate e.start) hProj).trans
      (identified.cellMap_coordinate cell host.edge.start).symm
  have hEnd : ordPt se.source se.last = oEnd :=
    (congrArg (fun e : OrientedEdge vertices.count => vertices.coordinate e.finish) hProj).trans
      (identified.cellMap_coordinate cell host.edge.finish).symm
  exact (dyadicDefectOf_eq ordRead ordPt d se).trans (dyadicEdgeWedge_pair_congr hPolyL hPolyR hStart hEnd d)

/-- Ordinary face readback and subdivided interior wedge bound (zero `Caps`/`Perimeter` binders). -/
public theorem ordFace_wedge_readback
    (firstOrd : LeafPrimitives firstRows models stage)
    (lastOrd : LeafPrimitives lastRows models stage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth)
    (target : Rational) (targetPos : 0 < target)
    (d : Nat) (hOrdD : ordFaceDepth models firstRows lastRows assembly target targetPos ≤ d)
    (ordIdx : Fin assembly.count) :
    let ordRead (f : Fin assembly.count) (z : Canonical) : PrimitivePoint :=
      ⟨(firstOrd.facePolynomial assembly f).eval z, (lastOrd.facePolynomial assembly f).eval z⟩
    let ordPt (f : Fin assembly.count) (slot : Fin 3) : Canonical :=
      vertices.coordinate (corner (assembly.triangulation.faces f) slot)
    triangleWedgeArea
        ⟨firstOrd.cornerValues assembly ordIdx 0, lastOrd.cornerValues assembly ordIdx 0⟩
        ⟨firstOrd.cornerValues assembly ordIdx 1, lastOrd.cornerValues assembly ordIdx 1⟩
        ⟨firstOrd.cornerValues assembly ordIdx 2, lastOrd.cornerValues assembly ordIdx 2⟩ =
      triangleWedgeArea (ordRead ordIdx (ordPt ordIdx 0)) (ordRead ordIdx (ordPt ordIdx 1))
        (ordRead ordIdx (ordPt ordIdx 2)) ∧
    normSq (dyadicTriangleBoundaryWedge (ordRead ordIdx) (ordPt ordIdx 0) (ordPt ordIdx 1) (ordPt ordIdx 2) d) ≤
      target := by
  intro ordRead ordPt
  have hC (s : Fin 3) :
      (⟨firstOrd.cornerValues assembly ordIdx s, lastOrd.cornerValues assembly ordIdx s⟩ : PrimitivePoint) =
        ordRead ordIdx (ordPt ordIdx s) :=
    congrArg₂ PrimitivePoint.mk (firstOrd.cornerValues_at assembly ordIdx s)
      (lastOrd.cornerValues_at assembly ordIdx s)
  exact ⟨triangleWedgeArea_congr_corners (hC 0) (hC 1) (hC 2) rfl,
    ordFace_dyadicBoundary_le models firstRows lastRows assembly ordered target targetPos stage
      firstOrd lastOrd d hOrdD ordIdx⟩

end HostAndRegionReadback

section CapFaceReadback

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  (frame : FixedSlopeFrame original)
  {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  (caps : Caps saved fine fineRealized)
  {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
  (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)

/-- Fixed-slope cap face readback and subdivided interior wedge bound (zero `LeafModels`/`Perimeter` binders). -/
public theorem capFace_wedge_readback
    (target : Rational) (targetPos : 0 < target)
    {sampleStage modelDepth : Nat}
    (leftTbl : FixedSlopeTables frame caps firstRows sampleStage modelDepth)
    (rightTbl : FixedSlopeTables frame caps lastRows sampleStage modelDepth)
    (sameBanks : leftTbl.1 = rightTbl.1)
    (hModel : capRefDepth frame firstRows lastRows target targetPos ≤ modelDepth)
    (d : Nat) (hDepth : capFaceAndRowDepth frame firstRows lastRows target targetPos ≤ d)
    (row : Fin caps.counts.count) (capFace : Fin (rowTriangles fineRealized caps row).length) :
    let hole := Fin.cast caps.counts.count_eq row
    let G := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let pt (slot : Fin 3) :=
      FaceQuery.chartParameter G cap (FaceQuery.CornerBank.queries G cap (leftTbl.1.get hole) capFace slot) sampleStage
    let pair (z : Canonical) : PrimitivePoint :=
      ⟨(leftTbl.get hole).2.primitive.value.eval z, (rightTbl.get hole).2.primitive.value.eval z⟩
    triangleWedgeArea
        ⟨leftTbl.primitiveTables.get row capFace 0, rightTbl.primitiveTables.get row capFace 0⟩
        ⟨leftTbl.primitiveTables.get row capFace 1, rightTbl.primitiveTables.get row capFace 1⟩
        ⟨leftTbl.primitiveTables.get row capFace 2, rightTbl.primitiveTables.get row capFace 2⟩ =
      triangleWedgeArea (pair (pt 0)) (pair (pt 1)) (pair (pt 2)) ∧
    normSq (dyadicTriangleBoundaryWedge pair (pt 0) (pt 1) (pt 2) d) ≤ target := by
  intro hole G cap pt pair
  have hCap := capFace_dyadicBoundary_le frame caps firstRows lastRows target targetPos
    leftTbl rightTbl sameBanks hModel d hDepth hole capFace
  have hC (s : Fin 3) :
      (⟨leftTbl.primitiveTables.get row capFace s,
        rightTbl.primitiveTables.get row capFace s⟩ : PrimitivePoint) =
      ⟨(leftTbl.get hole).2.values.get capFace s, (rightTbl.get hole).2.values.get capFace s⟩ :=
    congrArg₂ PrimitivePoint.mk
      (congrArg (fun v : PrimitiveValues 3 => v s) (leftTbl.primitiveTables_get row capFace))
      (congrArg (fun v : PrimitiveValues 3 => v s) (rightTbl.primitiveTables_get row capFace))
  exact ⟨triangleWedgeArea_congr_corners (hC 0) (hC 1) (hC 2) hCap.1, hCap.2⟩

end CapFaceReadback

section PureBudget

/-- Common per-face / per-contact rational threshold paying the strict `(target / 4) / 4` triangle-sum bound. -/
public def sourceWedgeCommonTarget (faceCount intCount expCount : Nat)
    (target : Rational) (targetPos : 0 < target) :
    { t : Rational // 0 < t ∧
      2 * ((faceCount : Rational) ^ 2 * t) +
        4 * ((intCount : Rational) ^ 2 * t) +
        4 * ((expCount : Rational) ^ 2 * t) < (target / 4) / 4 } := by
  have hQPos : 0 < (target / 4) / 4 :=
    Data.Rat.Bounds.Quarter.quarter_pos (Data.Rat.Bounds.Quarter.quarter_pos targetPos)
  let denom : Rational :=
    2 * (faceCount : Rational) ^ 2 + 4 * (intCount : Rational) ^ 2 + 4 * (expCount : Rational) ^ 2 + 1
  have hDenPos : 0 < denom := by
    have hNonneg : 0 ≤ 2 * (faceCount : Rational) ^ 2 + 4 * (intCount : Rational) ^ 2 +
        4 * (expCount : Rational) ^ 2 :=
      add_nonneg
        (add_nonneg
          (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _))
          (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _)))
        (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _))
    exact Arithmetic.add_pos_of_nonneg_of_pos_direct hNonneg (by decide)
  let t : Rational := ((target / 4) / 4) / denom
  have htPos : 0 < t := Field.div_pos_direct hQPos hDenPos
  refine ⟨t, htPos, ?_⟩
  have hMul : t * denom = (target / 4) / 4 := Rat.Fraction.Field.div_mul_cancel_of_ne _ denom hDenPos.ne'
  have hSplit : 2 * ((faceCount : Rational) ^ 2 * t) +
      4 * ((intCount : Rational) ^ 2 * t) +
      4 * ((expCount : Rational) ^ 2 * t) + t = (target / 4) / 4 := by
    calc
      2 * ((faceCount : Rational) ^ 2 * t) +
          4 * ((intCount : Rational) ^ 2 * t) +
          4 * ((expCount : Rational) ^ 2 * t) + t
        = t * denom := by dsimp only [denom]; ring1
      _ = (target / 4) / 4 := hMul
  let S : Rational :=
    2 * ((faceCount : Rational) ^ 2 * t) + 4 * ((intCount : Rational) ^ 2 * t) + 4 * ((expCount : Rational) ^ 2 * t)
  have hLt : S + 0 < S + t := Arithmetic.add_lt_add_left_direct htPos S
  exact (show S = S + 0 by ring1).trans_lt (hLt.trans_eq hSplit)

end PureBudget

end Purelib.Curves.Superelliptic.Periods.HigherDegree
