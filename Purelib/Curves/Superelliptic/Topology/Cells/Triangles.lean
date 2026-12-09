module

public import Purelib.Curves.Superelliptic.Topology.Cells.Components
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Superelliptic.Ramification.Linear
import Purelib.Data.List.Nodup
import Purelib.Curves.Superelliptic.Topology.Profile
import Purelib.Topology.BranchedCover.Attachment.Subdivision
public import Purelib.Topology.Mesh.DualWalks
public import Purelib.Topology.Mesh.CornerWalks
import Purelib.Topology.Mesh.CornerWalks.Blocks
import Purelib.Curves.Superelliptic.Topology.Cells.Connectivity
import Purelib.Data.List.Append
import Purelib.Data.Fin.Product.Code
import Purelib.Data.Fin
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.Fin.Bijection.Sum
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Mesh.EdgeCancellation.Boundary
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Original hemisphere cells subdivided at their lifted edges

Finite branch and infinity vertices keep their original labels. Each lifted
edge has its own midpoint and each original hemisphere has its own center.
Two triangles per original boundary edge preserve digons and parallel edges.
The lower hemisphere reverses both triangle orientations.
-/

namespace Purelib.Curves.Superelliptic.Curve.CellPreparation

open Purelib.Data
open Purelib.Data.Vector
open Purelib.Data.Fin.Product
open Purelib.Data.Fin (Bijection divNat modNat divNat_mkDivMod modNat_mkDivMod
  mkDivMod_divNat_modNat)
open Purelib.Topology.BranchedCover
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Mesh
open Purelib.Algebra.FiniteSum.Fin

variable {sheets : Nat} {curve : Curve sheets}

/-- Embed each original finite-branch or infinity-component label in the first vertex block. -/
@[expose] public def vertexLabel {branches components edges faces : Nat} :
    Sum (Fin branches) (Fin components) → Fin ((branches + components) + (edges + faces)) :=
  Sum.elim (fun branch => (branch.castAdd components).castAdd (edges + faces))
    (fun component => (Fin.natAdd branches component).castAdd (edges + faces))

/-- Give the same original lifted edge one midpoint label in the second vertex block. -/
private def midpointLabel {branches components faceCount sheets baseCount : Nat}
    (edge : Attachment.Edge sheets baseCount) :
    Fin ((branches + components) + (sheets * baseCount + faceCount)) :=
  Fin.natAdd (branches + components) ((Code.encode edge.base edge.sheet).castAdd faceCount)

/-- Read the original upper or lower hemisphere as its bounded block index. -/
private def hemisphereIndex : Attachment.Hemisphere → Fin 2
  | .upper => ⟨0, by decide⟩
  | .lower => ⟨1, by decide⟩

/-- Give the same original hemisphere face one center label in the final vertex block. -/
private def centerLabel {branches components edgeCount sheets : Nat} (face : Attachment.Face sheets) :
    Fin ((branches + components) + (edgeCount + sheets * 2)) :=
  Fin.natAdd (branches + components)
    (Fin.natAdd edgeCount (Code.encode (hemisphereIndex face.hemisphere) face.lift))

/-- Reverse one original triangle while retaining all three actual vertex labels. -/
private def reverseTriangle {vertexCount : Nat} (triangle : OrientedTriangle vertexCount) :
    OrientedTriangle vertexCount := ⟨triangle.first, triangle.third, triangle.second⟩

/-- Construct one edge sector once and orient both triangles by their original hemisphere. -/
private def orientedPair {sheets baseCount vertexCount : Nat} {Vertex : Type}
    {edgeStart edgeFinish : Attachment.Edge sheets baseCount → Vertex}
    (attachment : Attachment.CyclicAttachment sheets baseCount Vertex edgeStart edgeFinish)
    (vertices : Vertex → Fin vertexCount) (midpoint : Attachment.Edge sheets baseCount → Fin vertexCount)
    (center : Fin vertexCount) (hemisphere : Attachment.Hemisphere) (base : Fin baseCount) :
    OrientedTriangle vertexCount × OrientedTriangle vertexCount :=
  let pair := attachment.trianglePair vertices midpoint center base
  match hemisphere with
  | .upper => pair
  | .lower => (reverseTriangle pair.1, reverseTriangle pair.2)

/-- Original vertices, lifted-edge midpoints and hemisphere centers have pairwise distinct labels. -/
private theorem labels_distinct {branches components sheets baseCount : Nat}
    (vertex : Sum (Fin branches) (Fin components)) (edge : Attachment.Edge sheets baseCount)
    (face : Attachment.Face sheets) :
    centerLabel (branches := branches) (components := components) (edgeCount := sheets * baseCount) face ≠
        vertexLabel (edges := sheets * baseCount) (faces := sheets * 2) vertex ∧
      vertexLabel (edges := sheets * baseCount) (faces := sheets * 2) vertex ≠
        midpointLabel (faceCount := sheets * 2) edge ∧
      midpointLabel (branches := branches) (components := components) (faceCount := sheets * 2) edge ≠
        centerLabel face := by
  have vertexBound :
      (vertexLabel (edges := sheets * baseCount) (faces := sheets * 2) vertex).val < branches + components := by
    cases vertex with
    | inl branch =>
      change branch.val < branches + components
      have bound := branch.isLt
      omega0
    | inr component =>
      change branches + component.val < branches + components
      exact Nat.add_lt_add_left component.isLt branches
  have midpointLower : branches + components ≤
      (midpointLabel (branches := branches) (components := components) (faceCount := sheets * 2) edge).val := by
    change branches + components ≤ branches + components + (Code.encode edge.base edge.sheet).val
    omega0
  have midpointUpper :
      (midpointLabel (branches := branches) (components := components) (faceCount := sheets * 2) edge).val <
        (branches + components) + sheets * baseCount := by
    change branches + components + (Code.encode edge.base edge.sheet).val < _
    exact Nat.add_lt_add_left (Code.encode edge.base edge.sheet).isLt _
  have centerLower : (branches + components) + sheets * baseCount ≤
      (centerLabel (branches := branches) (components := components) (edgeCount := sheets * baseCount) face).val := by
    change (branches + components) + sheets * baseCount ≤
      branches + components + (sheets * baseCount + (Code.encode (hemisphereIndex face.hemisphere) face.lift).val)
    omega0
  constructor
  · intro same
    have scalar := congrArg Fin.val same
    omega0
  constructor
  · intro same
    have scalar := congrArg Fin.val same
    omega0
  · intro same
    have scalar := congrArg Fin.val same
    omega0

public section

/-- The original vertices, distinct lifted-edge midpoints and original hemisphere centers form three blocks. -/
@[expose] def triangleVertexCount (prepared : curve.CellPreparation) : Nat :=
  (curve.polynomial.natDegree + prepared.components.components.length) +
    (sheets * (curve.polynomial.natDegree + 1) + sheets * 2)

/-- Subdivide an actual retained face-boundary occurrence into its original oriented triangle pair.

The same stored face attachment supplies the edge and its endpoints. Separate
edge and face blocks distinguish parallel edges and hemisphere centers,
independently of whether the degree is coprime to the sheet count.
-/
def trianglePair (prepared : curve.CellPreparation) (face : Attachment.Face sheets)
    (base : Fin (curve.polynomial.natDegree + 1)) :
    OrientedTriangle prepared.triangleVertexCount × OrientedTriangle prepared.triangleVertexCount :=
  orientedPair (prepared.complex.faceBoundary face) vertexLabel midpointLabel (centerLabel face) face.hemisphere base

/-- Both triangles at every original boundary occurrence have three distinct vertices.

The three disjoint label blocks separate all vertices even when the
original polygon is a digon or distinct original edges share endpoints.
Reversing the lower hemisphere preserves these scalar inequalities.
-/
theorem trianglePair_distinct (prepared : curve.CellPreparation) (face : Attachment.Face sheets)
    (base : Fin (curve.polynomial.natDegree + 1)) :
    let pair := prepared.trianglePair face base
    (pair.1.first ≠ pair.1.second ∧ pair.1.second ≠ pair.1.third ∧ pair.1.third ≠ pair.1.first) ∧
      (pair.2.first ≠ pair.2.second ∧ pair.2.second ≠ pair.2.third ∧ pair.2.third ≠ pair.2.first) := by
  let attachment := prepared.complex.faceBoundary face
  let edge := attachment.edgeAt base
  have first := labels_distinct
    (prepared.components.edgeStart prepared.positions edge) edge face
  have last := labels_distinct
    (prepared.components.edgeFinish prepared.positions edge) edge face
  unfold trianglePair orientedPair
  split
  · exact ⟨first, last.2.2.symm, last.2.1.symm, last.1.symm⟩
  · exact ⟨⟨first.2.2.symm, first.2.1.symm, first.1.symm⟩, last⟩

/-- Sum the two actual oriented wedge readings of a retained edge sector. -/
private def pairArea {count : Nat} (points : Fin count → PrimitivePoint)
    (pair : OrientedTriangle count × OrientedTriangle count) : Gaussian.Basic.Canonical :=
  triangleWedgeArea (points pair.1.first) (points pair.1.second) (points pair.1.third) +
    triangleWedgeArea (points pair.2.first) (points pair.2.second) (points pair.2.third)

/-- Read the two halves of the original lifted edge through its retained endpoint and midpoint labels. -/
private def edgeReading (prepared : curve.CellPreparation) (points : Fin prepared.triangleVertexCount → PrimitivePoint)
    (edge : Attachment.Edge sheets (curve.polynomial.natDegree + 1)) : Gaussian.Basic.Canonical :=
  edgeArea (points (vertexLabel (prepared.components.edgeStart prepared.positions edge)))
      (points (midpointLabel edge)) +
    edgeArea (points (midpointLabel edge))
      (points (vertexLabel (prepared.components.edgeFinish prepared.positions edge)))

/-- The original radial occurrences cancel around each retained oriented hemisphere face. -/
private theorem face_area_sum (prepared : curve.CellPreparation) (face : Attachment.Face sheets)
    (points : Fin prepared.triangleVertexCount → PrimitivePoint) :
    (sumFin fun base => pairArea points (prepared.trianglePair face base)) =
      match face.hemisphere with
      | .upper => sumFin fun base => prepared.edgeReading points ((prepared.complex.faceBoundary face).edgeAt base)
      | .lower => -(sumFin fun base =>
          prepared.edgeReading points ((prepared.complex.faceBoundary face).edgeAt base)) := by
  let attachment := prepared.complex.faceBoundary face
  have radial := attachment.trianglePair_wedge_sum vertexLabel midpointLabel (centerLabel face) points
  cases hemisphere : face.hemisphere with
  | upper =>
    exact (sumFin_congr fun base => by
      unfold trianglePair orientedPair
      rewrite [hemisphere]
      rfl).trans radial
  | lower =>
    calc
      _ = sumFin (fun base => -pairArea points
          (attachment.trianglePair vertexLabel midpointLabel (centerLabel face) base)) := by
        apply sumFin_congr
        intro base
        unfold trianglePair orientedPair
        rewrite [hemisphere]
        unfold pairArea reverseTriangle triangleWedgeArea
        ring1
      _ = -(sumFin fun base => pairArea points
          (attachment.trianglePair vertexLabel midpointLabel (centerLabel face) base)) := sumFin_neg _
      _ = _ := congrArg Neg.neg radial

/-- The saved lower-sheet bijections cancel the complete upper and lower subdivided edge readings. -/
private theorem hemisphere_areas_cancel (prepared : curve.CellPreparation)
    (points : Fin prepared.triangleVertexCount → PrimitivePoint) :
    (sumFin fun sheet : Fin sheets => sumFin fun base =>
      pairArea points (prepared.trianglePair ⟨.upper, sheet⟩ base)) +
      (sumFin fun sheet : Fin sheets => sumFin fun base =>
        pairArea points (prepared.trianglePair ⟨.lower, sheet⟩ base)) = 0 := by
  have upper (sheet : Fin sheets) :
      (sumFin fun base => pairArea points (prepared.trianglePair ⟨.upper, sheet⟩ base)) =
        sumFin fun base => prepared.edgeReading points ⟨base, sheet⟩ :=
    (prepared.face_area_sum ⟨.upper, sheet⟩ points).trans
      (sumFin_congr fun base => congrArg (prepared.edgeReading points)
        (prepared.faceBoundary_edgeAt ⟨.upper, sheet⟩ base))
  have lower (sheet : Fin sheets) :
      (sumFin fun base => pairArea points (prepared.trianglePair ⟨.lower, sheet⟩ base)) =
        -(sumFin fun base => prepared.edgeReading points ⟨base, (prepared.lowers.get base).forward sheet⟩) :=
    (prepared.face_area_sum ⟨.lower, sheet⟩ points).trans
      (congrArg Neg.neg (sumFin_congr fun base => congrArg (prepared.edgeReading points)
        (prepared.faceBoundary_edgeAt ⟨.lower, sheet⟩ base)))
  have matched :
      (sumFin fun sheet : Fin sheets => sumFin fun base =>
        prepared.edgeReading points ⟨base, (prepared.lowers.get base).forward sheet⟩) =
        sumFin fun sheet : Fin sheets => sumFin fun base => prepared.edgeReading points ⟨base, sheet⟩ :=
    (sumFin_swap _).trans ((sumFin_congr fun base =>
      (prepared.lowers.get base).sum_forward (fun sheet => prepared.edgeReading points ⟨base, sheet⟩)).trans
        (sumFin_swap _).symm)
  calc
    _ = (sumFin fun sheet : Fin sheets => sumFin fun base => prepared.edgeReading points ⟨base, sheet⟩) +
        -(sumFin fun sheet : Fin sheets => sumFin fun base =>
          prepared.edgeReading points ⟨base, (prepared.lowers.get base).forward sheet⟩) :=
      congrArg₂ (· + ·) (sumFin_congr upper) ((sumFin_congr lower).trans (sumFin_neg _))
    _ = 0 := by
      rewrite [matched]
      ring1

/-- Sum the same stored face spine as the two complete original hemisphere tables. -/
private theorem sum_faces (prepared : curve.CellPreparation)
    (value : Attachment.Face sheets → Gaussian.Basic.Canonical) :
    (sumFin fun index : Fin prepared.complex.faces.length =>
      value (prepared.complex.faces[index.val]'index.isLt)) =
      (sumFin fun sheet : Fin sheets => value ⟨.upper, sheet⟩) +
        (sumFin fun sheet : Fin sheets => value ⟨.lower, sheet⟩) := by
  have enumeration : Attachment.liftedFaces sheets =
      (List.ofFn fun sheet : Fin sheets => Attachment.Face.mk .upper sheet) ++
        (List.ofFn fun sheet : Fin sheets => Attachment.Face.mk .lower sheet) := by
    unfold Attachment.liftedFaces
    rewrite [List.OfFn.Basic.ofFn_succ, List.OfFn.Basic.ofFn_succ]
    change _ ++ (_ ++ []) = _
    exact congrArg (List.append _) (List.Append.append_nil _)
  calc
    _ = (prepared.complex.faces.map value).sum :=
      (sumFin_eq_list_sum _).trans
        (congrArg List.sum (List.OfFn.Basic.ofFn_map_cast prepared.complex.faces rfl value))
    _ = ((List.ofFn fun sheet : Fin sheets => value ⟨.upper, sheet⟩) ++
        (List.ofFn fun sheet : Fin sheets => value ⟨.lower, sheet⟩)).sum := by
      rewrite [prepared.faces_eq, enumeration, List.Map.map_append, List.OfFn.Basic.map_ofFn,
        List.OfFn.Basic.map_ofFn]
      rfl
    _ = (List.ofFn fun sheet : Fin sheets => value ⟨.upper, sheet⟩).sum +
        (List.ofFn fun sheet : Fin sheets => value ⟨.lower, sheet⟩).sum :=
      List.Fold.sum_append (fun _ => by ring1) (fun _ _ _ => by ring1) _ _
    _ = _ := congrArg₂ (· + ·) (sumFin_eq_list_sum _).symm (sumFin_eq_list_sum _).symm

/-- The actual oriented pair at every original face occurrence and every bounded original base edge. -/
abbrev TrianglePairs (prepared : curve.CellPreparation) :=
  DependentVector fun face : Fin prepared.complex.faces.length =>
    DependentVector fun base : Fin (curve.polynomial.natDegree + 1) =>
      {pair : OrientedTriangle prepared.triangleVertexCount × OrientedTriangle prepared.triangleVertexCount //
        pair = prepared.trianglePair (prepared.complex.faces[face.val]'face.isLt) base}

/-- Materialize the complete oriented triangle bank using the same saved original cell complex.

The original degree and component counts are bound before the entry functions.
Endpoint and midpoint label functions share those actual values. Each face
reads its stored attachment and center before producing its edge sectors.
Later lookups consume these saved triangles without reconstructing a polygon.
-/
def prepareTrianglePairs (prepared : curve.CellPreparation) : prepared.TrianglePairs :=
  let branches := curve.polynomial.natDegree
  let components := prepared.components.components.length
  let edges := sheets * (branches + 1)
  let faces := sheets * 2
  let vertices := vertexLabel (branches := branches) (components := components) (edges := edges) (faces := faces)
  let midpoint := midpointLabel (branches := branches) (components := components) (faceCount := faces)
  let starts := prepared.components.edgeStart prepared.positions
  let finishes := fun edge : Attachment.Edge sheets (branches + 1) =>
    prepared.components.vertexAbove prepared.positions
      (Fin.Cyclic.Successor.cyclicSuccessor (Nat.zero_lt_succ branches) edge.base) edge.sheet
  let complex := prepared.complex
  DependentVector.ofFn fun faceIndex =>
    let face := complex.faces[faceIndex.val]'faceIndex.isLt
    let attachment := complex.faceBoundary face
    let center := centerLabel (branches := branches) (components := components) (edgeCount := edges) face
    DependentVector.ofFn fun base =>
      ⟨orientedPair (edgeStart := starts) (edgeFinish := finishes)
        attachment vertices midpoint center face.hemisphere base, rfl⟩

/-- The number of actual subdivided triangle occurrences in the saved face enumeration. -/
@[expose] def triangleCount (prepared : curve.CellPreparation) : Nat :=
  prepared.complex.faces.length * ((curve.polynomial.natDegree + 1) * 2)

namespace TrianglePairs

variable {prepared : curve.CellPreparation}

/-- Read the same stored triangle pair with its complete original face-and-edge identity. -/
@[expose] def get (pairs : prepared.TrianglePairs) (face : Fin prepared.complex.faces.length)
    (base : Fin (curve.polynomial.natDegree + 1)) :
    {pair : OrientedTriangle prepared.triangleVertexCount × OrientedTriangle prepared.triangleVertexCount //
      pair = prepared.trianglePair (prepared.complex.faces[face.val]'face.isLt) base} :=
  DependentVector.get (DependentVector.get pairs face) base

/-- Read one actual stored triangle in original face, boundary-edge and pair order. -/
def triangle (pairs : prepared.TrianglePairs) (index : Fin prepared.triangleCount) :
    OrientedTriangle prepared.triangleVertexCount :=
  let pair := pairs.get (divNat index) (divNat (modNat index))
  if (modNat (modNat index)).val = 0 then pair.val.1 else pair.val.2

/-- Whole-value lookup transport preserves the original face, sector and selected half. -/
private theorem triangle_at (pairs : prepared.TrianglePairs) (face : Fin prepared.complex.faces.length)
    (base : Fin (curve.polynomial.natDegree + 1)) (half : Fin 2) :
    pairs.triangle (face.mkDivMod (base.mkDivMod half)) =
      if half.val = 0 then (pairs.get face base).val.1 else (pairs.get face base).val.2 := by
  have faceRead := divNat_mkDivMod face (base.mkDivMod half)
  have baseRead :=
    (congrArg (divNat (leftSize := curve.polynomial.natDegree + 1) (rightSize := 2))
      (modNat_mkDivMod face (base.mkDivMod half))).trans (divNat_mkDivMod base half)
  have halfRead :=
    (congrArg (modNat (leftSize := curve.polynomial.natDegree + 1) (rightSize := 2))
      (modNat_mkDivMod face (base.mkDivMod half))).trans (modNat_mkDivMod base half)
  have pairRead := congrArg₂
    (fun (face : Fin prepared.complex.faces.length) (base : Fin (curve.polynomial.natDegree + 1)) =>
      (pairs.get face base).val) faceRead baseRead
  exact congrArg₂
    (fun (pair : OrientedTriangle prepared.triangleVertexCount × OrientedTriangle prepared.triangleVertexCount)
      (half : Fin 2) => if half.val = 0 then pair.1 else pair.2) pairRead halfRead

/-- A flat bank retains each actual triangle with its exact original pair lookup identity. -/
abbrev Triangles (pairs : prepared.TrianglePairs) :=
  DependentVector fun index : Fin prepared.triangleCount =>
    {actual : OrientedTriangle prepared.triangleVertexCount // actual = pairs.triangle index}

/-- Materialize the same stored triangles in their complete ordered face table.

The face and base counts are bound before the entry callback. Quotient and
remainder select the original pair; no polygon or triangle is reconstructed.
-/
def flatten (pairs : prepared.TrianglePairs) : pairs.Triangles :=
  let faceCount := prepared.complex.faces.length
  let baseCount := curve.polynomial.natDegree + 1
  DependentVector.ofFn (size := faceCount * (baseCount * 2)) fun index =>
    let pair := pairs.get (divNat index) (divNat (modNat index))
    ⟨if (modNat (modNat index)).val = 0 then pair.val.1 else pair.val.2, rfl⟩

/-- Every side of the same retained flat triangle is a nonloop. -/
theorem triangle_nonloop (pairs : prepared.TrianglePairs) (index : Fin prepared.triangleCount) (side : Fin 3) :
    ((pairs.triangle index).edge side).start ≠ ((pairs.triangle index).edge side).finish := by
  let face := divNat index
  let base := divNat (modNat index)
  have distinct := prepared.trianglePair_distinct (prepared.complex.faces[face.val]'face.isLt) base
  have stored := (pairs.get face base).property
  unfold triangle
  split
  · apply OrientedTriangle.edge_nonloop
    · exact (congrArg (fun pair => pair.1.first ≠ pair.1.second) stored).mpr distinct.1.1
    · exact (congrArg (fun pair => pair.1.second ≠ pair.1.third) stored).mpr distinct.1.2.1
    · exact (congrArg (fun pair => pair.1.third ≠ pair.1.first) stored).mpr distinct.1.2.2
  · apply OrientedTriangle.edge_nonloop
    · exact (congrArg (fun pair => pair.2.first ≠ pair.2.second) stored).mpr distinct.2.1
    · exact (congrArg (fun pair => pair.2.second ≠ pair.2.third) stored).mpr distinct.2.2.1
    · exact (congrArg (fun pair => pair.2.third ≠ pair.2.first) stored).mpr distinct.2.2.2

/-- The flat table's wedge sum is the same complete ordered sum of its original stored sectors. -/
private theorem wedge_sum_pairs (pairs : prepared.TrianglePairs)
    (points : Fin prepared.triangleVertexCount → PrimitivePoint) :
    triangleWedgeSum points pairs.triangle =
      sumFin fun face : Fin prepared.complex.faces.length => sumFin fun base =>
        pairArea points (prepared.trianglePair (prepared.complex.faces[face.val]'face.isLt) base) := by
  unfold triangleWedgeSum triangleCount
  rewrite [sumFin_product]
  apply sumFin_congr
  intro face
  rewrite [sumFin_product]
  apply sumFin_congr
  intro base
  calc
    _ = pairArea points (pairs.get face base).val := by
      rewrite [sumFin_succ, sumFin_succ]
      rewrite [pairs.triangle_at face base 0, pairs.triangle_at face base (Fin.succ 0)]
      rewrite [ite_eq_left (by decide : (0 : Fin 2).val = 0),
        ite_eq_right (by decide : ((0 : Fin 1).succ).val ≠ 0)]
      dsimp only
      change _ + (_ + 0) = _
      unfold pairArea
      ring1
    _ = _ := congrArg (pairArea points) (pairs.get face base).property

/-- The complete actual triangle bank has zero wedge sum for every pair of vertex readings.

Radial occurrences cancel around the original polygon boundaries. The
same saved lower-sheet bijections pair the upper and lower edge halves,
including every actual infinity component and every original face label.
-/
theorem wedge_zero (pairs : prepared.TrianglePairs) (points : Fin prepared.triangleVertexCount → PrimitivePoint) :
    triangleWedgeSum points pairs.triangle = 0 :=
  (pairs.wedge_sum_pairs points).trans
    ((prepared.sum_faces (fun face => sumFin fun base => pairArea points (prepared.trianglePair face base))).trans
      (prepared.hemisphere_areas_cancel points))

namespace Triangles

variable {pairs : prepared.TrianglePairs}

/-- Read the actual retained triangle with its complete original pair identity. -/
@[expose] def get (triangles : pairs.Triangles) (index : Fin prepared.triangleCount) :
    {actual : OrientedTriangle prepared.triangleVertexCount // actual = pairs.triangle index} :=
  DependentVector.get triangles index

/-- Every bounded side of the stored flat bank has different initial and final labels. -/
theorem nonloop (triangles : pairs.Triangles) (index : Fin prepared.triangleCount) (side : Fin 3) :
    (((triangles.get index).val).edge side).start ≠ (((triangles.get index).val).edge side).finish :=
  (congrArg (fun triangle => (triangle.edge side).start ≠ (triangle.edge side).finish)
    (triangles.get index).property).mpr (pairs.triangle_nonloop index side)

/-- Reading the retained flat bank preserves the universal cancellation of the original hemisphere sectors. -/
theorem wedge_zero (triangles : pairs.Triangles) (points : Fin prepared.triangleVertexCount → PrimitivePoint) :
    triangleWedgeSum points (fun index => (triangles.get index).val) = 0 := by
  have same : triangleWedgeSum points (fun index => (triangles.get index).val) =
      triangleWedgeSum points pairs.triangle := by
    unfold triangleWedgeSum
    apply sumFin_congr
    intro index
    exact congrArg
      (fun triangle : OrientedTriangle prepared.triangleVertexCount =>
        triangleWedgeArea (points triangle.first) (points triangle.second) (points triangle.third))
      (triangles.get index).property
  exact same.trans (pairs.wedge_zero points)

/-- Construct the original cancellation triangulation on the same saved triangles with empty boundary.

Every complete side occurrence is a nonloop, and all primitive-pair
readings cancel by the retained hemisphere incidence. The existing finite
cancellation procedure therefore leaves no boundary. This constructs
closed combinatorial incidence; chart coverage and geometric gluing are
separate obligations.
-/
def triangulate (triangles : pairs.Triangles) :
    {mesh : Triangulation prepared.triangleVertexCount prepared.triangleCount //
      mesh.boundary = [] ∧ ∀ index, mesh.faces index = (triangles.get index).val} := by
  let faces := fun index => (triangles.get index).val
  let mesh := EdgeCancellation.triangulateFaces faces
  refine ⟨mesh, ?_, fun _ => rfl⟩
  apply EdgeCancellation.triangulateFaces_boundary_eq_nil
  · intro edge member
    rcases (triangleEdgeOccurrences_mem_iff faces edge).mp member with ⟨face, side, same⟩
    exact (congrArg (fun edge => edge.start ≠ edge.finish) same).mp (triangles.nonloop face side)
  · exact triangles.wedge_zero

end Triangles

end TrianglePairs

/-- The complete bank contains four oriented triangles per original lifted base edge.

Both actual hemispheres contribute their original sheet ranges. Two
triangles per retained boundary edge give this count even in degree one
and with multiple infinity components; it asserts no geometric coverage.
-/
theorem triangle_count (prepared : curve.CellPreparation) :
    2 * (curve.polynomial.natDegree + 1) * prepared.complex.faces.length =
      4 * ((curve.polynomial.natDegree + 1) * sheets) := by
  have faces : prepared.complex.faces.length = 2 * sheets :=
    (congrArg (fun complex => complex.faces.length) prepared.complex_eq).trans
      (prepared.components.cellComplex_faceCount prepared.positions prepared.lowers)
  rewrite [faces, Nat.mul_assoc]
  exact (congrArg (2 * ·) (Nat.mul_left_comm (curve.polynomial.natDegree + 1) 2 sheets)).trans
    (Nat.mul_assoc 2 2 ((curve.polynomial.natDegree + 1) * sheets)).symm

/-- The original two hemisphere blocks in their retained sheet order. -/
private theorem face_spine (prepared : curve.CellPreparation) :
    prepared.complex.faces =
      (List.ofFn fun sheet : Fin sheets => Attachment.Face.mk .upper sheet) ++
        (List.ofFn fun sheet : Fin sheets => Attachment.Face.mk .lower sheet) := by
  refine prepared.faces_eq.trans ?_
  unfold Attachment.liftedFaces
  rewrite [List.OfFn.Basic.ofFn_succ, List.OfFn.Basic.ofFn_succ]
  change _ ++ (_ ++ []) = _
  exact congrArg (List.append _) (List.Append.append_nil _)

/-- The original face enumeration has its two saved sheet blocks. -/
private theorem face_count (prepared : curve.CellPreparation) :
    prepared.complex.faces.length = 2 * sheets :=
  (congrArg List.length prepared.faces_eq).trans (Attachment.liftedFaces_length sheets)

/-- Locate the original face by its actual hemisphere and sheet, without search. -/
private def facePosition (prepared : curve.CellPreparation) (face : Attachment.Face sheets) :
    Fin prepared.complex.faces.length :=
  match face.hemisphere with
  | .upper => ⟨face.lift.val, by
      have count := prepared.face_count
      have bound := face.lift.isLt
      omega0⟩
  | .lower => ⟨sheets + face.lift.val, by
      have count := prepared.face_count
      have bound := face.lift.isLt
      omega0⟩

/-- The arithmetic face position reads the same original saved face. -/
private theorem facePosition_read (prepared : curve.CellPreparation) (face : Attachment.Face sheets) :
    prepared.complex.faces[(prepared.facePosition face).val]'(prepared.facePosition face).isLt = face := by
  have spine := prepared.face_spine
  cases face with
  | mk hemisphere sheet =>
      cases hemisphere with
      | upper =>
          change prepared.complex.faces[sheet.val]'_ = _
          have bound := Nat.lt_of_lt_of_eq (prepared.facePosition ⟨.upper, sheet⟩).isLt
            (congrArg List.length spine)
          exact (getElem_congr spine rfl (prepared.facePosition ⟨.upper, sheet⟩).isLt).trans
            ((List.Append.getElem_append_left _ _ sheet.val
              (Nat.lt_of_lt_of_eq sheet.isLt List.OfFn.Basic.length_ofFn.symm) bound).trans
                (List.OfFn.Basic.getElem_ofFn _ sheet _))
      | lower =>
          change prepared.complex.faces[sheets + sheet.val]'_ = _
          have shift : (List.ofFn fun lift : Fin sheets => Attachment.Face.mk .upper lift).length + sheet.val =
              sheets + sheet.val := congrArg (· + sheet.val) List.OfFn.Basic.length_ofFn
          have bound := Nat.lt_of_lt_of_eq (prepared.facePosition ⟨.lower, sheet⟩).isLt
            (congrArg List.length spine)
          exact (getElem_congr spine shift.symm
            (prepared.facePosition ⟨.lower, sheet⟩).isLt).trans
              ((List.Append.getElem_append_right _ _ sheet.val
                (Nat.lt_of_lt_of_eq sheet.isLt List.OfFn.Basic.length_ofFn.symm)
                (shift.symm ▸ bound)).trans (List.OfFn.Basic.getElem_ofFn _ sheet _))

/-- Recover the same original bounded face position after its saved face lookup. -/
private theorem facePosition_get (prepared : curve.CellPreparation)
    (index : Fin prepared.complex.faces.length) :
    prepared.facePosition (prepared.complex.faces[index.val]'index.isLt) = index := by
  have bound := index.isLt
  have count := prepared.face_count
  by_cases upper : index.val < sheets
  · let sheet : Fin sheets := ⟨index.val, upper⟩
    have position : prepared.facePosition ⟨.upper, sheet⟩ = index := Fin.ext rfl
    have value := prepared.facePosition_read ⟨.upper, sheet⟩
    have read : prepared.complex.faces[index.val]'index.isLt = Attachment.Face.mk .upper sheet :=
      (congrArg (fun i : Fin prepared.complex.faces.length => prepared.complex.faces[i.val]'i.isLt)
        position).symm.trans value
    exact (congrArg prepared.facePosition read).trans position
  · let sheet : Fin sheets := ⟨index.val - sheets, by omega0⟩
    have position : prepared.facePosition ⟨.lower, sheet⟩ = index := by
      apply Fin.ext
      change sheets + (index.val - sheets) = index.val
      omega0
    have value := prepared.facePosition_read ⟨.lower, sheet⟩
    have read : prepared.complex.faces[index.val]'index.isLt = Attachment.Face.mk .lower sheet :=
      (congrArg (fun i : Fin prepared.complex.faces.length => prepared.complex.faces[i.val]'i.isLt)
        position).symm.trans value
    exact (congrArg prepared.facePosition read).trans position

/-- Encode the original face, sector and half without changing the flat bank order. -/
@[expose] def triangleIndex (prepared : curve.CellPreparation)
    (face : Fin prepared.complex.faces.length) (base : Fin (curve.polynomial.natDegree + 1)) (half : Fin 2) :
    Fin prepared.triangleCount := face.mkDivMod (base.mkDivMod half)

/-- Two bounded half positions are exactly the original zero and one readings. -/
private theorem half_cases (index : Fin 2) : index = 0 ∨ index = 1 := by
  by_cases zero : index.val = 0
  · exact .inl (Fin.ext zero)
  · right
    apply Fin.ext
    have bound := index.isLt
    change index.val = 1
    omega0

/-- Three bounded side positions retain their original zero, one and two readings. -/
private theorem side_cases (index : Fin 3) : index = 0 ∨ index = 1 ∨ index = 2 := by
  by_cases zero : index.val = 0
  · exact .inl (Fin.ext zero)
  · by_cases one : index.val = 1
    · exact .inr (.inl (Fin.ext one))
    · right; right
      apply Fin.ext
      have bound := index.isLt
      change index.val = 2
      omega0

/-- The original vertex embedding preserves its finite branch or infinity-component occurrence. -/
private theorem vertexLabel_injective {branches components edges faces : Nat} :
    Function.Injective (vertexLabel (branches := branches) (components := components)
      (edges := edges) (faces := faces)) := by
  intro first last same
  have value := congrArg Fin.val same
  cases first with
  | inl first =>
      cases last with
      | inl last => exact congrArg Sum.inl (Fin.ext value)
      | inr last =>
          change first.val = branches + last.val at value
          have bound := first.isLt
          omega0
  | inr first =>
      cases last with
      | inl last =>
          change branches + first.val = last.val at value
          have bound := last.isLt
          omega0
      | inr last =>
          apply congrArg Sum.inr
          apply Fin.ext
          change branches + first.val = branches + last.val at value
          omega0

/-- The midpoint embedding recovers both original bounded coordinates of a lifted edge. -/
private theorem midpointLabel_injective {branches components faceCount sheets baseCount : Nat} :
    Function.Injective (midpointLabel (branches := branches) (components := components)
      (faceCount := faceCount) (sheets := sheets) (baseCount := baseCount)) := by
  intro first last same
  have value := congrArg Fin.val same
  have codes : Code.encode first.base first.sheet = Code.encode last.base last.sheet := by
    apply Fin.ext
    change branches + components + (Code.encode first.base first.sheet).val =
      branches + components + (Code.encode last.base last.sheet).val at value
    omega0
  have positive : 0 < sheets := (Nat.zero_le first.sheet.val).trans_lt first.sheet.isLt
  have coordinates : first.base = last.base ∧ first.sheet = last.sheet :=
    ⟨(Code.first_encode positive first.base first.sheet).symm.trans
        ((congrArg (Code.first positive) codes).trans (Code.first_encode positive last.base last.sheet)),
      (Code.second_encode positive first.base first.sheet).symm.trans
        ((congrArg (Code.second positive) codes).trans (Code.second_encode positive last.base last.sheet))⟩
  cases first with
  | mk firstBase firstSheet =>
      cases last with
      | mk lastBase lastSheet =>
          cases coordinates.1
          cases coordinates.2
          rfl

/-- The center embedding recovers the original hemisphere and its retained lift. -/
private theorem centerLabel_injective {branches components edgeCount sheets : Nat} :
    Function.Injective (centerLabel (branches := branches) (components := components)
      (edgeCount := edgeCount) (sheets := sheets)) := by
  intro first last same
  have value := congrArg Fin.val same
  have codes : Code.encode (hemisphereIndex first.hemisphere) first.lift =
      Code.encode (hemisphereIndex last.hemisphere) last.lift := by
    apply Fin.ext
    change branches + components + (edgeCount + (Code.encode (hemisphereIndex first.hemisphere) first.lift).val) =
      branches + components + (edgeCount + (Code.encode (hemisphereIndex last.hemisphere) last.lift).val) at value
    omega0
  have positive : 0 < sheets := (Nat.zero_le first.lift.val).trans_lt first.lift.isLt
  have hemispheres := (Code.first_encode positive (hemisphereIndex first.hemisphere) first.lift).symm.trans
    ((congrArg (Code.first positive) codes).trans
      (Code.first_encode positive (hemisphereIndex last.hemisphere) last.lift))
  have lifts := (Code.second_encode positive (hemisphereIndex first.hemisphere) first.lift).symm.trans
    ((congrArg (Code.second positive) codes).trans
      (Code.second_encode positive (hemisphereIndex last.hemisphere) last.lift))
  have hemisphere : first.hemisphere = last.hemisphere := by
    cases f : first.hemisphere <;> cases l : last.hemisphere
    · rfl
    · rewrite [f, l] at hemispheres
      have bad := congrArg Fin.val hemispheres
      change 0 = 1 at bad
      exact Nat.noConfusion bad
    · rewrite [f, l] at hemispheres
      have bad := congrArg Fin.val hemispheres
      change 1 = 0 at bad
      exact Nat.noConfusion bad
    · rfl
  cases first with
  | mk firstHemisphere firstLift =>
      cases last with
      | mk lastHemisphere lastLift =>
          cases hemisphere
          cases lifts
          rfl

/-- Three disjoint original label blocks read the retained vertex, edge or face value. -/
private abbrev LabelNode (prepared : curve.CellPreparation) :=
  Sum prepared.components.Vertex
    (Sum (Attachment.Edge sheets (curve.polynomial.natDegree + 1)) (Attachment.Face sheets))

/-- Read a vertex, midpoint or center through its original finite-block embedding. -/
private def nodeLabel (prepared : curve.CellPreparation) : prepared.LabelNode → Fin prepared.triangleVertexCount :=
  Sum.elim vertexLabel (Sum.elim midpointLabel centerLabel)

/-- The disjoint block reading preserves every original vertex, edge and face identity. -/
private theorem nodeLabel_injective (prepared : curve.CellPreparation) : Function.Injective prepared.nodeLabel := by
  intro first last same
  cases first with
  | inl first =>
      cases last with
      | inl last => exact congrArg Sum.inl (vertexLabel_injective same)
      | inr last =>
          cases last with
          | inl last => exact ((labels_distinct first last (Attachment.Face.mk .upper last.sheet)).2.1 same).elim
          | inr last =>
              exact ((labels_distinct first (Attachment.Edge.mk 0 last.lift) last).1 same.symm).elim
  | inr first =>
      cases first with
      | inl first =>
          cases last with
          | inl last => exact ((labels_distinct last first (Attachment.Face.mk .upper first.sheet)).2.1 same.symm).elim
          | inr last =>
              cases last with
              | inl last => exact congrArg (fun edge => Sum.inr (Sum.inl edge)) (midpointLabel_injective same)
              | inr last =>
                  exact ((labels_distinct (.inr (prepared.positions.get first.sheet).1) first last).2.2 same).elim
      | inr first =>
          cases last with
          | inl last => exact ((labels_distinct last (Attachment.Edge.mk 0 first.lift) first).1 same).elim
          | inr last =>
              cases last with
              | inl last =>
                  exact ((labels_distinct (.inr (prepared.positions.get last.sheet).1) last first).2.2 same.symm).elim
              | inr last => exact congrArg (fun face => Sum.inr (Sum.inr face)) (centerLabel_injective same)

/-- Read a branch's successor base or the common zero base beneath an infinity component. -/
private def vertexBase (prepared : curve.CellPreparation) : prepared.components.Vertex →
    Fin (curve.polynomial.natDegree + 1) :=
  Sum.elim Fin.succ (fun _ => 0)

/-- Every retained lifted vertex preserves the base beneath its original occurrence. -/
private theorem vertexBase_vertexAbove (prepared : curve.CellPreparation)
    (base : Fin (curve.polynomial.natDegree + 1)) (sheet : Fin sheets) :
    prepared.vertexBase (prepared.components.vertexAbove prepared.positions base sheet) = base := by
  refine Fin.cases_induction (motive := fun base =>
    prepared.vertexBase (prepared.components.vertexAbove prepared.positions base sheet) = base) ?_ ?_ base
  · rfl
  · intro branch
    rfl

/-- The successor base of an original lifted edge differs from its start even for a digon. -/
private theorem edge_endpoints_different (prepared : curve.CellPreparation)
    (edge : Attachment.Edge sheets (curve.polynomial.natDegree + 1)) :
    prepared.components.edgeStart prepared.positions edge ≠
      prepared.components.edgeFinish prepared.positions edge := by
  intro same
  have values := (prepared.vertexBase_vertexAbove edge.base edge.sheet).symm.trans
    ((congrArg prepared.vertexBase same).trans
      (prepared.vertexBase_vertexAbove
        (Fin.Cyclic.Successor.cyclicSuccessor (Nat.zero_lt_succ _) edge.base) edge.sheet))
  have degree := curve.degreePositive
  have bound := edge.base.isLt
  have scalar := congrArg Fin.val values
  unfold Fin.Cyclic.Successor.cyclicSuccessor at scalar
  split at scalar <;> dsimp only at scalar <;> omega0

/-- Read the two noncentral nodes of one retained oriented half sector. -/
private def innerNodes (prepared : curve.CellPreparation) (face : Attachment.Face sheets)
    (base : Fin (curve.polynomial.natDegree + 1)) (half : Fin 2) :
    prepared.LabelNode × prepared.LabelNode :=
  let edge := (prepared.complex.faceBoundary face).edgeAt base
  let midpoint : prepared.LabelNode := .inr (.inl edge)
  let first : prepared.LabelNode := .inl (prepared.components.edgeStart prepared.positions edge)
  let last : prepared.LabelNode := .inl (prepared.components.edgeFinish prepared.positions edge)
  match face.hemisphere with
  | .upper => if half.val = 0 then (first, midpoint) else (midpoint, last)
  | .lower => if half.val = 0 then (midpoint, first) else (last, midpoint)

/-- Read the original directed side through its retained center and noncentral nodes. -/
private def sectorNodes (prepared : curve.CellPreparation) (face : Attachment.Face sheets)
    (base : Fin (curve.polynomial.natDegree + 1)) (half : Fin 2) (side : Fin 3) :
    prepared.LabelNode × prepared.LabelNode :=
  let inner := prepared.innerNodes face base half
  let center : prepared.LabelNode := .inr (.inr face)
  if side.val = 0 then (center, inner.1) else if side.val = 1 then inner else (inner.2, center)

/-- The central block distinguishes the original three bounded side positions. -/
private def nodeSide (prepared : curve.CellPreparation) (nodes : prepared.LabelNode × prepared.LabelNode) : Nat :=
  match nodes.1, nodes.2 with
  | .inr (.inr _), _ => 0
  | _, .inr (.inr _) => 2
  | _, _ => 1

/-- The side code reads its same original side independently of hemisphere and half. -/
private theorem nodeSide_read (prepared : curve.CellPreparation) (face : Attachment.Face sheets)
    (base : Fin (curve.polynomial.natDegree + 1)) (half : Fin 2) (side : Fin 3) :
    prepared.nodeSide (prepared.sectorNodes face base half side) = side.val := by
  rcases half_cases half with rfl | rfl <;>
    rcases side_cases side with rfl | rfl | rfl <;>
      cases face with | mk hemisphere lift => cases hemisphere <;> rfl

/-- The original stored sector side is exactly the reading of its same retained nodes. -/
private theorem sectorNodes_read (prepared : curve.CellPreparation) (face : Attachment.Face sheets)
    (base : Fin (curve.polynomial.natDegree + 1)) (half : Fin 2) (side : Fin 3) :
    (if half.val = 0 then (prepared.trianglePair face base).1 else
      (prepared.trianglePair face base).2).edge side =
      ⟨prepared.nodeLabel (prepared.sectorNodes face base half side).1,
        prepared.nodeLabel (prepared.sectorNodes face base half side).2⟩ := by
  rcases half_cases half with rfl | rfl <;>
    rcases side_cases side with rfl | rfl | rfl <;>
      cases face with | mk hemisphere lift => cases hemisphere <;> rfl

/-- Within a retained hemisphere, its complete lifted edge recovers the original base and face. -/
private theorem faceEdge_recover (prepared : curve.CellPreparation) (first last : Attachment.Face sheets)
    (firstBase lastBase : Fin (curve.polynomial.natDegree + 1))
    (hemisphere : first.hemisphere = last.hemisphere)
    (same : (prepared.complex.faceBoundary first).edgeAt firstBase =
      (prepared.complex.faceBoundary last).edgeAt lastBase) : first = last ∧ firstBase = lastBase := by
  have readings := (prepared.faceBoundary_edgeAt first firstBase).symm.trans
    (same.trans (prepared.faceBoundary_edgeAt last lastBase))
  have bases := congrArg Attachment.Edge.base readings
  have sheets := congrArg Attachment.Edge.sheet readings
  dsimp only at bases
  cases bases
  have lifts : first.lift = last.lift := by
    cases first with
    | mk firstHemisphere firstLift =>
        cases last with
        | mk lastHemisphere lastLift =>
            cases hemisphere
            cases firstHemisphere with
            | upper => exact sheets
            | lower => exact (prepared.lowers.get firstBase).forward_injective sheets
  constructor
  · cases first with
    | mk firstHemisphere firstLift =>
        cases last with
        | mk lastHemisphere lastLift =>
            cases hemisphere
            cases lifts
            rfl
  · rfl

/-- Equality of initial vertex readings within one saved face recovers its base occurrence. -/
private theorem startBase_recover (prepared : curve.CellPreparation) (face : Attachment.Face sheets)
    (first last : Fin (curve.polynomial.natDegree + 1))
    (same : prepared.components.edgeStart prepared.positions ((prepared.complex.faceBoundary face).edgeAt first) =
      prepared.components.edgeStart prepared.positions ((prepared.complex.faceBoundary face).edgeAt last)) :
    first = last := by
  have readings := congrArg prepared.vertexBase same
  have left := prepared.vertexBase_vertexAbove
    ((prepared.complex.faceBoundary face).edgeAt first).base
    ((prepared.complex.faceBoundary face).edgeAt first).sheet
  have right := prepared.vertexBase_vertexAbove
    ((prepared.complex.faceBoundary face).edgeAt last).base
    ((prepared.complex.faceBoundary face).edgeAt last).sheet
  exact ((prepared.complex.faceBoundary face).followsBase first).symm.trans
    (left.symm.trans (readings.trans (right.trans ((prepared.complex.faceBoundary face).followsBase last))))

/-- Equality of terminal vertex readings within one saved face recovers its base occurrence. -/
private theorem finishBase_recover (prepared : curve.CellPreparation) (face : Attachment.Face sheets)
    (first last : Fin (curve.polynomial.natDegree + 1))
    (same : prepared.components.edgeFinish prepared.positions ((prepared.complex.faceBoundary face).edgeAt first) =
      prepared.components.edgeFinish prepared.positions ((prepared.complex.faceBoundary face).edgeAt last)) :
    first = last := by
  have readings := congrArg prepared.vertexBase same
  have left := prepared.vertexBase_vertexAbove
    (Fin.Cyclic.Successor.cyclicSuccessor (Nat.zero_lt_succ _)
      ((prepared.complex.faceBoundary face).edgeAt first).base)
    ((prepared.complex.faceBoundary face).edgeAt first).sheet
  have right := prepared.vertexBase_vertexAbove
    (Fin.Cyclic.Successor.cyclicSuccessor (Nat.zero_lt_succ _)
      ((prepared.complex.faceBoundary face).edgeAt last).base)
    ((prepared.complex.faceBoundary face).edgeAt last).sheet
  have successors := left.symm.trans (readings.trans right)
  have bases := (Fin.Cyclic.Successor.bijection (Nat.zero_lt_succ _)).forward_injective successors
  exact ((prepared.complex.faceBoundary face).followsBase first).symm.trans
    (bases.trans ((prepared.complex.faceBoundary face).followsBase last))

/-- A noncentral initial node and its same retained face recover the half and base. -/
private theorem secondNode_recover (prepared : curve.CellPreparation) (face : Attachment.Face sheets)
    (first last : Fin (curve.polynomial.natDegree + 1)) (firstHalf lastHalf : Fin 2)
    (same : (prepared.innerNodes face first firstHalf).1 = (prepared.innerNodes face last lastHalf).1) :
    first = last ∧ firstHalf = lastHalf := by
  rcases face with ⟨hemisphere, lift⟩
  cases hemisphere with
  | upper =>
      rcases half_cases firstHalf with rfl | rfl <;> rcases half_cases lastHalf with rfl | rfl
      · exact ⟨prepared.startBase_recover _ first last (Sum.inl.inj same), rfl⟩
      · exact (Sum.inl_ne_inr same).elim
      · exact (Sum.inr_ne_inl same).elim
      · have edges := Sum.inl.inj (Sum.inr.inj same)
        exact ⟨(prepared.faceEdge_recover _ _ first last rfl edges).2, rfl⟩
  | lower =>
      rcases half_cases firstHalf with rfl | rfl <;> rcases half_cases lastHalf with rfl | rfl
      · have edges := Sum.inl.inj (Sum.inr.inj same)
        exact ⟨(prepared.faceEdge_recover _ _ first last rfl edges).2, rfl⟩
      · exact (Sum.inr_ne_inl same).elim
      · exact (Sum.inl_ne_inr same).elim
      · exact ⟨prepared.finishBase_recover _ first last (Sum.inl.inj same), rfl⟩

/-- A noncentral terminal node and its same retained face recover the half and base. -/
private theorem thirdNode_recover (prepared : curve.CellPreparation) (face : Attachment.Face sheets)
    (first last : Fin (curve.polynomial.natDegree + 1)) (firstHalf lastHalf : Fin 2)
    (same : (prepared.innerNodes face first firstHalf).2 = (prepared.innerNodes face last lastHalf).2) :
    first = last ∧ firstHalf = lastHalf := by
  rcases face with ⟨hemisphere, lift⟩
  cases hemisphere with
  | upper =>
      rcases half_cases firstHalf with rfl | rfl <;> rcases half_cases lastHalf with rfl | rfl
      · have edges := Sum.inl.inj (Sum.inr.inj same)
        exact ⟨(prepared.faceEdge_recover _ _ first last rfl edges).2, rfl⟩
      · exact (Sum.inr_ne_inl same).elim
      · exact (Sum.inl_ne_inr same).elim
      · exact ⟨prepared.finishBase_recover _ first last (Sum.inl.inj same), rfl⟩
  | lower =>
      rcases half_cases firstHalf with rfl | rfl <;> rcases half_cases lastHalf with rfl | rfl
      · exact ⟨prepared.startBase_recover _ first last (Sum.inl.inj same), rfl⟩
      · exact (Sum.inl_ne_inr same).elim
      · exact (Sum.inr_ne_inl same).elim
      · have edges := Sum.inl.inj (Sum.inr.inj same)
        exact ⟨(prepared.faceEdge_recover _ _ first last rfl edges).2, rfl⟩

/-- A directed midpoint side preserves its complete original face, base and half occurrence. -/
private theorem innerNodes_recover (prepared : curve.CellPreparation) (first last : Attachment.Face sheets)
    (firstBase lastBase : Fin (curve.polynomial.natDegree + 1)) (firstHalf lastHalf : Fin 2)
    (same : prepared.innerNodes first firstBase firstHalf = prepared.innerNodes last lastBase lastHalf) :
    first = last ∧ firstBase = lastBase ∧ firstHalf = lastHalf := by
  rcases first with ⟨firstHemisphere, firstLift⟩
  rcases last with ⟨lastHemisphere, lastLift⟩
  rcases half_cases firstHalf with rfl | rfl <;>
    rcases half_cases lastHalf with rfl | rfl <;> cases firstHemisphere <;> cases lastHemisphere
  · have edges := Sum.inl.inj (Sum.inr.inj (congrArg Prod.snd same))
    have recovered := prepared.faceEdge_recover (Attachment.Face.mk .upper firstLift)
      (Attachment.Face.mk .upper lastLift) firstBase lastBase rfl edges
    exact ⟨recovered.1, recovered.2, rfl⟩
  · exact (Sum.inl_ne_inr (congrArg Prod.fst same)).elim
  · exact (Sum.inr_ne_inl (congrArg Prod.fst same)).elim
  · have edges := Sum.inl.inj (Sum.inr.inj (congrArg Prod.fst same))
    have recovered := prepared.faceEdge_recover (Attachment.Face.mk .lower firstLift)
      (Attachment.Face.mk .lower lastLift) firstBase lastBase rfl edges
    exact ⟨recovered.1, recovered.2, rfl⟩
  · exact (Sum.inl_ne_inr (congrArg Prod.fst same)).elim
  · have edges := Sum.inl.inj (Sum.inr.inj (congrArg Prod.snd same))
    have vertices := Sum.inl.inj (congrArg Prod.fst same)
    exact (prepared.edge_endpoints_different _
      (vertices.trans (congrArg (prepared.components.edgeFinish prepared.positions) edges.symm))).elim
  · have edges := Sum.inl.inj (Sum.inr.inj (congrArg Prod.fst same))
    have vertices := Sum.inl.inj (congrArg Prod.snd same)
    exact (prepared.edge_endpoints_different _
      (vertices.trans (congrArg (prepared.components.edgeFinish prepared.positions) edges.symm))).elim
  · exact (Sum.inr_ne_inl (congrArg Prod.fst same)).elim
  · exact (Sum.inr_ne_inl (congrArg Prod.fst same)).elim
  · have edges := Sum.inl.inj (Sum.inr.inj (congrArg Prod.fst same))
    have vertices := Sum.inl.inj (congrArg Prod.snd same)
    exact (prepared.edge_endpoints_different _
      ((congrArg (prepared.components.edgeStart prepared.positions) edges).trans vertices.symm)).elim
  · have edges := Sum.inl.inj (Sum.inr.inj (congrArg Prod.snd same))
    have vertices := Sum.inl.inj (congrArg Prod.fst same)
    exact (prepared.edge_endpoints_different _
      ((congrArg (prepared.components.edgeStart prepared.positions) edges).trans vertices.symm)).elim
  · exact (Sum.inl_ne_inr (congrArg Prod.fst same)).elim
  · have edges := Sum.inl.inj (Sum.inr.inj (congrArg Prod.fst same))
    have recovered := prepared.faceEdge_recover (Attachment.Face.mk .upper firstLift)
      (Attachment.Face.mk .upper lastLift) firstBase lastBase rfl edges
    exact ⟨recovered.1, recovered.2, rfl⟩
  · exact (Sum.inr_ne_inl (congrArg Prod.fst same)).elim
  · exact (Sum.inl_ne_inr (congrArg Prod.fst same)).elim
  · have edges := Sum.inl.inj (Sum.inr.inj (congrArg Prod.snd same))
    have recovered := prepared.faceEdge_recover (Attachment.Face.mk .lower firstLift)
      (Attachment.Face.mk .lower lastLift) firstBase lastBase rfl edges
    exact ⟨recovered.1, recovered.2, rfl⟩

/-- One original directed side recovers its face, base, half and local side position. -/
private theorem sectorNodes_injective (prepared : curve.CellPreparation)
    (first last : Attachment.Face sheets) (firstBase lastBase : Fin (curve.polynomial.natDegree + 1))
    (firstHalf lastHalf : Fin 2) (firstSide lastSide : Fin 3)
    (same : prepared.sectorNodes first firstBase firstHalf firstSide =
      prepared.sectorNodes last lastBase lastHalf lastSide) :
    first = last ∧ firstBase = lastBase ∧ firstHalf = lastHalf ∧ firstSide = lastSide := by
  have sides : firstSide = lastSide := Fin.ext
    ((prepared.nodeSide_read first firstBase firstHalf firstSide).symm.trans
      ((congrArg prepared.nodeSide same).trans (prepared.nodeSide_read last lastBase lastHalf lastSide)))
  cases sides
  rcases side_cases firstSide with rfl | rfl | rfl
  · have faces := Sum.inr.inj (Sum.inr.inj (congrArg Prod.fst same))
    cases faces
    have recovered := prepared.secondNode_recover first firstBase lastBase firstHalf lastHalf
      (congrArg Prod.snd same)
    exact ⟨rfl, recovered.1, recovered.2, rfl⟩
  · have recovered := prepared.innerNodes_recover first last firstBase lastBase firstHalf lastHalf same
    exact ⟨recovered.1, recovered.2.1, recovered.2.2, rfl⟩
  · have faces := Sum.inr.inj (Sum.inr.inj (congrArg Prod.snd same))
    cases faces
    have recovered := prepared.thirdNode_recover first firstBase lastBase firstHalf lastHalf
      (congrArg Prod.fst same)
    exact ⟨rfl, recovered.1, recovered.2, rfl⟩

namespace TrianglePairs.Triangles

open Purelib.Topology.Mesh.DualWalks

variable {prepared : curve.CellPreparation} {pairs : prepared.TrianglePairs}

/-- Read the same actual stored triangle at its original face, sector and half. -/
theorem get_triangleIndex (triangles : pairs.Triangles) (face : Fin prepared.complex.faces.length)
    (base : Fin (curve.polynomial.natDegree + 1)) (half : Fin 2) :
    (triangles.get (prepared.triangleIndex face base half)).val =
      if half.val = 0 then
        (prepared.trianglePair (prepared.complex.faces[face.val]'face.isLt) base).1
      else (prepared.trianglePair (prepared.complex.faces[face.val]'face.isLt) base).2 :=
  (triangles.get _).property.trans ((pairs.triangle_at face base half).trans
    (congrArg (fun pair : OrientedTriangle prepared.triangleVertexCount ×
      OrientedTriangle prepared.triangleVertexCount => if half.val = 0 then pair.1 else pair.2)
        (pairs.get face base).property))

/-- The first stored half keeps the original center, edge-start and midpoint labels. -/
private theorem first_read (triangles : pairs.Triangles) (face : Fin prepared.complex.faces.length)
    (base : Fin (curve.polynomial.natDegree + 1)) :
    (triangles.get (prepared.triangleIndex face base 0)).val =
      let original := prepared.complex.faces[face.val]'face.isLt
      let edge := (prepared.complex.faceBoundary original).edgeAt base
      match original.hemisphere with
      | .upper => ⟨centerLabel original, vertexLabel (prepared.components.edgeStart prepared.positions edge),
          midpointLabel edge⟩
      | .lower => ⟨centerLabel original, midpointLabel edge,
          vertexLabel (prepared.components.edgeStart prepared.positions edge)⟩ := by
  refine (triangles.get_triangleIndex face base 0).trans ?_
  change (prepared.trianglePair (prepared.complex.faces[face.val]'face.isLt) base).1 = _
  unfold trianglePair orientedPair
  dsimp only
  cases hemisphere : (prepared.complex.faces[face.val]'face.isLt).hemisphere <;> rfl

/-- The second stored half keeps the original center, midpoint and edge-finish labels. -/
private theorem last_read (triangles : pairs.Triangles) (face : Fin prepared.complex.faces.length)
    (base : Fin (curve.polynomial.natDegree + 1)) :
    (triangles.get (prepared.triangleIndex face base 1)).val =
      let original := prepared.complex.faces[face.val]'face.isLt
      let edge := (prepared.complex.faceBoundary original).edgeAt base
      match original.hemisphere with
      | .upper => ⟨centerLabel original, midpointLabel edge,
          vertexLabel (prepared.components.edgeFinish prepared.positions edge)⟩
      | .lower => ⟨centerLabel original, vertexLabel (prepared.components.edgeFinish prepared.positions edge),
          midpointLabel edge⟩ := by
  refine (triangles.get_triangleIndex face base 1).trans ?_
  change (prepared.trianglePair (prepared.complex.faces[face.val]'face.isLt) base).2 = _
  unfold trianglePair orientedPair
  dsimp only
  cases hemisphere : (prepared.complex.faces[face.val]'face.isLt).hemisphere <;> rfl

/-- The two saved halves cross their same original center-to-midpoint diagonal. -/
private def pairStep (triangles : pairs.Triangles) (face : Fin prepared.complex.faces.length)
    (base : Fin (curve.polynomial.natDegree + 1)) :
    DualWalk (fun index => (triangles.get index).val)
      (prepared.triangleIndex face base 0) (prepared.triangleIndex face base 1) := by
  let original := prepared.complex.faces[face.val]'face.isLt
  let edge := (prepared.complex.faceBoundary original).edgeAt base
  have firstRead := triangles.first_read face base
  have lastRead := triangles.last_read face base
  dsimp only at firstRead lastRead
  cases hemisphere : (prepared.complex.faces[face.val]'face.isLt).hemisphere with
  | upper =>
      rewrite [hemisphere] at firstRead lastRead
      refine .cons ⟨midpointLabel edge, centerLabel original⟩ ?_ ?_ (.nil _)
      · rewrite [firstRead]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rewrite [lastRead]
        exact List.mem_cons_self
  | lower =>
      rewrite [hemisphere] at firstRead lastRead
      refine .cons ⟨centerLabel original, midpointLabel edge⟩ ?_ ?_ (.nil _)
      · rewrite [firstRead]
        exact List.mem_cons_self
      · rewrite [lastRead]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Consecutive saved sectors cross their same retained center-to-vertex radial side. -/
private def nextStep (triangles : pairs.Triangles) (face : Fin prepared.complex.faces.length)
    (base : Fin curve.polynomial.natDegree) :
    DualWalk (fun index => (triangles.get index).val)
      (prepared.triangleIndex face base.castSucc 1) (prepared.triangleIndex face base.succ 0) := by
  let original := prepared.complex.faces[face.val]'face.isLt
  let attachment := prepared.complex.faceBoundary original
  let edge := attachment.edgeAt base.castSucc
  have joined := congrArg
    (vertexLabel (edges := sheets * (curve.polynomial.natDegree + 1)) (faces := sheets * 2))
    ((attachment.continuous base.castSucc).trans
      (congrArg (fun position => prepared.components.edgeStart prepared.positions (attachment.edgeAt position))
        (Purelib.Data.Fin.Cyclic.Successor.cyclicSuccessor_castSucc attachment.basePositive base)))
  have firstRead := triangles.last_read face base.castSucc
  have lastRead := triangles.first_read face base.succ
  dsimp only at firstRead lastRead
  rewrite [← joined] at lastRead
  cases hemisphere : (prepared.complex.faces[face.val]'face.isLt).hemisphere with
  | upper =>
      rewrite [hemisphere] at firstRead lastRead
      refine .cons ⟨vertexLabel (prepared.components.edgeFinish prepared.positions edge), centerLabel original⟩
        ?_ ?_ (.nil _)
      · rewrite [firstRead]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rewrite [lastRead]
        exact List.mem_cons_self
  | lower =>
      rewrite [hemisphere] at firstRead lastRead
      refine .cons ⟨centerLabel original, vertexLabel (prepared.components.edgeFinish prepared.positions edge)⟩
        ?_ ?_ (.nil _)
      · rewrite [firstRead]
        exact List.mem_cons_self
      · rewrite [lastRead]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Follow the retained sectors from the original zero sector to one bounded base index. -/
private def toBase (triangles : pairs.Triangles) (face : Fin prepared.complex.faces.length) :
    (number : Nat) → (bound : number < curve.polynomial.natDegree + 1) →
      DualWalk (fun index => (triangles.get index).val)
        (prepared.triangleIndex face 0 0) (prepared.triangleIndex face ⟨number, bound⟩ 0)
  | 0, _ => .nil _
  | number + 1, bound =>
      let base : Fin curve.polynomial.natDegree := ⟨number, by omega0⟩
      (toBase triangles face number (Nat.lt_of_succ_lt bound)).append
        ((triangles.pairStep face base.castSucc).append (triangles.nextStep face base))

/-- Connect the first saved sector to either actual half without rebuilding any triangle. -/
private def insideFace (triangles : pairs.Triangles) (face : Fin prepared.complex.faces.length)
    (base : Fin (curve.polynomial.natDegree + 1)) (half : Fin 2) :
    DualWalk (fun index => (triangles.get index).val)
      (prepared.triangleIndex face 0 0) (prepared.triangleIndex face base half) := by
  if zero : half.val = 0 then
    have same : half = 0 := Fin.ext zero
    subst half
    exact triangles.toBase face base.val base.isLt
  else
    have same : half = 1 := Fin.ext (by have bound := half.isLt; omega0)
    subst half
    exact (triangles.toBase face base.val base.isLt).append (triangles.pairStep face base)

open Purelib.Curves.Superelliptic.Charts.Infinity
open Purelib.Topology.Chain.PathBoundary

/-- The same lifted edge gives opposite saved first-half sides in its upper and lower faces. -/
private def edgeCrossing (triangles : pairs.Triangles)
    (edge : Attachment.Edge sheets (curve.polynomial.natDegree + 1)) :
    DualWalk (fun index => (triangles.get index).val)
      (prepared.triangleIndex (prepared.facePosition ⟨.upper, edge.sheet⟩) edge.base 0)
      (prepared.triangleIndex
        (prepared.facePosition ⟨.lower, (prepared.lowers.get edge.base).backward edge.sheet⟩) edge.base 0) := by
  let first : Attachment.Face sheets := ⟨.upper, edge.sheet⟩
  let last : Attachment.Face sheets := ⟨.lower, (prepared.lowers.get edge.base).backward edge.sheet⟩
  have firstRead := triangles.first_read (prepared.facePosition first) edge.base
  have lastRead := triangles.first_read (prepared.facePosition last) edge.base
  dsimp only at firstRead lastRead
  rewrite [prepared.facePosition_read first] at firstRead
  rewrite [prepared.facePosition_read last] at lastRead
  have occurrences := prepared.components.crossing_occurrences prepared.positions prepared.lowers (.inl edge)
  have firstEdge : (prepared.complex.faceBoundary first).edgeAt edge.base = edge :=
    (prepared.faceBoundary_edgeAt first edge.base).trans
      ((prepared.components.faceAttachment_edgeAt prepared.positions prepared.lowers first edge.base).symm.trans
        occurrences.1)
  have lastEdge : (prepared.complex.faceBoundary last).edgeAt edge.base = edge :=
    (prepared.faceBoundary_edgeAt last edge.base).trans
      ((prepared.components.faceAttachment_edgeAt prepared.positions prepared.lowers last edge.base).symm.trans
        occurrences.2)
  rewrite [firstEdge] at firstRead
  rewrite [lastEdge] at lastRead
  refine .cons ⟨vertexLabel (prepared.components.edgeStart prepared.positions edge), midpointLabel edge⟩
    ?_ ?_ (.nil _)
  · rewrite [firstRead]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · rewrite [lastRead]
    exact List.mem_cons_of_mem _ List.mem_cons_self

/-- Orient the same lifted-edge crossing by the original saved crossing direction. -/
private def crossingStep (triangles : pairs.Triangles) (crossing : Components.Crossing curve) :
    DualWalk (fun index => (triangles.get index).val)
      (prepared.triangleIndex
        (prepared.facePosition (prepared.components.crossingStart prepared.lowers crossing)) crossing.edge.base 0)
      (prepared.triangleIndex
        (prepared.facePosition (prepared.components.crossingFinish prepared.lowers crossing))
          crossing.edge.base 0) := by
  cases crossing with
  | inl edge => exact triangles.edgeCrossing edge
  | inr edge => exact (triangles.edgeCrossing edge).reverse

/-- The original first half of sector zero anchors each retained original hemisphere. -/
private def anchor (prepared : curve.CellPreparation) (face : Attachment.Face sheets) :
    Fin prepared.triangleCount := prepared.triangleIndex (prepared.facePosition face) 0 0

/-- Extend an original crossing by the same two retained within-face paths. -/
private def crossingPath (triangles : pairs.Triangles) (crossing : Components.Crossing curve) :
    DualWalk (fun index => (triangles.get index).val)
      (anchor prepared (prepared.components.crossingStart prepared.lowers crossing))
      (anchor prepared (prepared.components.crossingFinish prepared.lowers crossing)) :=
  (triangles.insideFace
    (prepared.facePosition (prepared.components.crossingStart prepared.lowers crossing)) crossing.edge.base 0).append
      ((triangles.crossingStep crossing).append
        (triangles.insideFace
          (prepared.facePosition (prepared.components.crossingFinish prepared.lowers crossing))
            crossing.edge.base 0).reverse)

/-- Follow the original saved crossing list without eliminating a path proposition into data. -/
private def followCrossings (triangles : pairs.Triangles) :
    (word : List (Components.Crossing curve)) → (first last : Attachment.Face sheets) →
      PathEndpoints (prepared.components.crossingStart prepared.lowers)
        (prepared.components.crossingFinish prepared.lowers) word first last →
      DualWalk (fun index => (triangles.get index).val) (anchor prepared first) (anchor prepared last)
  | [], first, _, valid =>
      Eq.mp (congrArg (fun last => DualWalk (fun index => (triangles.get index).val)
        (anchor prepared first) (anchor prepared last)) valid.nil_eq) (.nil _)
  | edge :: remaining, _, last, valid =>
      Eq.mpr (congrArg (fun first => DualWalk (fun index => (triangles.get index).val)
        (anchor prepared first) (anchor prepared last)) valid.cons_start)
          ((triangles.crossingPath edge).append
            (followCrossings triangles remaining _ last valid.cons_tail))

/-- Convert one retained original face path to the same saved flat triangle occurrence. -/
private def pathToTriangle (triangles : pairs.Triangles)
    (paths : prepared.components.Paths prepared.lowers prepared.complex.faces)
    (index : Fin prepared.triangleCount) :
    DualWalk (fun index => (triangles.get index).val)
      (anchor prepared (Components.rootFace curve)) index := by
  let face := divNat index
  let base := divNat (modNat index)
  let half := modNat (modNat index)
  let saved := paths.get face
  let crossed := triangles.followCrossings saved.val _ _ saved.property
  have position := prepared.facePosition_get face
  have rooted : DualWalk (fun index => (triangles.get index).val)
      (anchor prepared (Components.rootFace curve)) (prepared.triangleIndex face 0 0) :=
    Eq.mp (congrArg (fun target => DualWalk (fun index => (triangles.get index).val)
      (anchor prepared (Components.rootFace curve)) (prepared.triangleIndex target 0 0)) position) crossed
  have combined := rooted.append (triangles.insideFace face base half)
  have flat : prepared.triangleIndex face base half = index :=
    (congrArg (fun child => face.mkDivMod child) (Purelib.Data.Fin.mkDivMod_divNat_modNat (modNat index))).trans
      (Purelib.Data.Fin.mkDivMod_divNat_modNat index)
  exact Eq.mp (congrArg (fun last => DualWalk (fun index => (triangles.get index).val)
    (anchor prepared (Components.rootFace curve)) last) flat) combined

/-- Construct dual connectivity of the same retained flat triangle bank without supplied topology evidence.

Original face-crossing words are prepared once from the saved lower matchings.
The actual sector sides extend them to every flat occurrence, and the complete
root walks are materialized before the resulting connection's lookups.
-/
def dualConnection (triangles : pairs.Triangles) :
    DualConnection (fun index => (triangles.get index).val) :=
  let paths := prepared.preparePaths
  let root := anchor prepared (Components.rootFace curve)
  let walks := DependentVector.ofFn fun index : Fin prepared.triangleCount =>
    triangles.pathToTriangle paths index
  { root := root
    paths := fun index => DependentVector.get walks index }

/-- Read the same saved flat triangle's directed side through its original disjoint-block nodes. -/
private theorem edge_nodes (triangles : pairs.Triangles) (index : Fin prepared.triangleCount) (side : Fin 3) :
    ((triangles.get index).val).edge side =
      let face := prepared.complex.faces[(divNat index).val]'(divNat index).isLt
      let nodes := prepared.sectorNodes face (divNat (modNat index)) (modNat (modNat index)) side
      ⟨prepared.nodeLabel nodes.1, prepared.nodeLabel nodes.2⟩ := by
  let face := divNat index
  let base := divNat (modNat index)
  let half := modNat (modNat index)
  have pairRead := (pairs.get face base).property
  have triangleRead : (triangles.get index).val =
      if half.val = 0 then (prepared.trianglePair (prepared.complex.faces[face.val]'face.isLt) base).1
      else (prepared.trianglePair (prepared.complex.faces[face.val]'face.isLt) base).2 :=
    (triangles.get index).property.trans
      (congrArg (fun pair : OrientedTriangle prepared.triangleVertexCount ×
        OrientedTriangle prepared.triangleVertexCount => if half.val = 0 then pair.1 else pair.2) pairRead)
  exact (congrArg (fun triangle => triangle.edge side) triangleRead).trans
    (prepared.sectorNodes_read _ base half side)

/-- Equal directed sides of the same saved triangle bank retain their original face and side occurrence.

Disjoint center, midpoint and original-vertex blocks recover each sector.
Midpoints retain complete lifted-edge identities, and the original base
cycle separates the two endpoints even when its polygon is a digon.
-/
theorem edge_unique (triangles : pairs.Triangles) (first last : Fin prepared.triangleCount)
    (firstSide lastSide : Fin 3)
    (same : ((triangles.get first).val).edge firstSide = ((triangles.get last).val).edge lastSide) :
    first = last ∧ firstSide = lastSide := by
  let firstFace := divNat first
  let lastFace := divNat last
  let firstBase := divNat (modNat first)
  let lastBase := divNat (modNat last)
  let firstHalf := modNat (modNat first)
  let lastHalf := modNat (modNat last)
  let firstOriginal := prepared.complex.faces[firstFace.val]'firstFace.isLt
  let lastOriginal := prepared.complex.faces[lastFace.val]'lastFace.isLt
  have readings := (triangles.edge_nodes first firstSide).symm.trans
    (same.trans (triangles.edge_nodes last lastSide))
  have starts := prepared.nodeLabel_injective (congrArg OrientedEdge.start readings)
  have finishes := prepared.nodeLabel_injective (congrArg OrientedEdge.finish readings)
  have nodes := Prod.ext starts finishes
  have recovered := prepared.sectorNodes_injective firstOriginal lastOriginal
    firstBase lastBase firstHalf lastHalf firstSide lastSide nodes
  have faces : firstFace = lastFace := (prepared.facePosition_get firstFace).symm.trans
    ((congrArg prepared.facePosition recovered.1).trans (prepared.facePosition_get lastFace))
  have sectors : firstBase.mkDivMod firstHalf = lastBase.mkDivMod lastHalf :=
    congrArg₂ (fun (base : Fin (curve.polynomial.natDegree + 1)) (half : Fin 2) => base.mkDivMod half)
      recovered.2.1 recovered.2.2.1
  have original : firstFace.mkDivMod (firstBase.mkDivMod firstHalf) = first :=
    (congrArg (fun child => firstFace.mkDivMod child)
      (Purelib.Data.Fin.mkDivMod_divNat_modNat (modNat first))).trans
        (Purelib.Data.Fin.mkDivMod_divNat_modNat first)
  have final : lastFace.mkDivMod (lastBase.mkDivMod lastHalf) = last :=
    (congrArg (fun child => lastFace.mkDivMod child)
      (Purelib.Data.Fin.mkDivMod_divNat_modNat (modNat last))).trans
        (Purelib.Data.Fin.mkDivMod_divNat_modNat last)
  exact ⟨original.symm.trans ((congrArg₂
    (fun (face : Fin prepared.complex.faces.length) (sector : Fin ((curve.polynomial.natDegree + 1) * 2)) =>
      face.mkDivMod sector) faces sectors).trans final), recovered.2.2.2⟩

/-- The complete ordered directed-edge occurrence spine of the same saved triangle bank has no duplicates. -/
theorem edgeOccurrences_nodup (triangles : pairs.Triangles) :
    (triangleEdgeOccurrences (fun index => (triangles.get index).val)).Nodup :=
  triangleEdgeOccurrences_nodup _ fun first firstSide last lastSide =>
    triangles.edge_unique first last firstSide lastSide

/-- A property of both actual hemisphere branches holds for their same retained dependent reading. -/
private theorem hemisphere_property {Alpha : Type} (property : Alpha → Prop)
    (hemisphere : Attachment.Hemisphere)
    (upper : hemisphere = .upper → Alpha) (lower : hemisphere = .lower → Alpha)
    (upperAt : ∀ same, property (upper same)) (lowerAt : ∀ same, property (lower same)) :
    property (Attachment.Hemisphere.casesOn (motive := fun target => hemisphere = target → Alpha)
      hemisphere upper lower rfl) := by
  cases hemisphere
  · exact upperAt rfl
  · exact lowerAt rfl

/-- A route retaining one displayed original vertex at every crossed seam. -/
private abbrev StarPath (triangles : pairs.Triangles) (vertex : Fin prepared.triangleVertexCount)
    (first last : Fin prepared.triangleCount) :=
  {path : DualWalk (fun index => (triangles.get index).val) first last //
    CornerWalks.DualWalk.AtVertex vertex path}

/-- The saved half-sector diagonal contains its original face center. -/
private theorem pairStep_at_center (triangles : pairs.Triangles) (face : Fin prepared.complex.faces.length)
    (base : Fin (curve.polynomial.natDegree + 1)) :
    CornerWalks.DualWalk.AtVertex (centerLabel (prepared.complex.faces[face.val]'face.isLt))
      (triangles.pairStep face base) := by
  unfold pairStep
  apply hemisphere_property
  · intro same
    unfold Eq.ndrec
    rewrite [apply_eqRec (fun target _ =>
      (prepared.complex.faces[face.val]'face.isLt).hemisphere = target)]
    exact ⟨.inr rfl, trivial⟩
  · intro same
    unfold Eq.ndrec
    rewrite [apply_eqRec (fun target _ =>
      (prepared.complex.faces[face.val]'face.isLt).hemisphere = target)]
    exact ⟨.inl rfl, trivial⟩

/-- The saved half-sector diagonal contains its original complete lifted-edge midpoint. -/
private theorem pairStep_at_midpoint (triangles : pairs.Triangles) (face : Fin prepared.complex.faces.length)
    (base : Fin (curve.polynomial.natDegree + 1)) :
    CornerWalks.DualWalk.AtVertex
      (midpointLabel ((prepared.complex.faceBoundary (prepared.complex.faces[face.val]'face.isLt)).edgeAt base))
        (triangles.pairStep face base) := by
  unfold pairStep
  apply hemisphere_property
  · intro same
    unfold Eq.ndrec
    rewrite [apply_eqRec (fun target _ =>
      (prepared.complex.faces[face.val]'face.isLt).hemisphere = target)]
    exact ⟨.inl rfl, trivial⟩
  · intro same
    unfold Eq.ndrec
    rewrite [apply_eqRec (fun target _ =>
      (prepared.complex.faces[face.val]'face.isLt).hemisphere = target)]
    exact ⟨.inr rfl, trivial⟩

/-- Consecutive saved sectors join through a radial side incident to the same center. -/
private theorem nextStep_at_center (triangles : pairs.Triangles) (face : Fin prepared.complex.faces.length)
    (base : Fin curve.polynomial.natDegree) :
    CornerWalks.DualWalk.AtVertex (centerLabel (prepared.complex.faces[face.val]'face.isLt))
      (triangles.nextStep face base) := by
  unfold nextStep
  apply hemisphere_property
  · intro same
    unfold Eq.ndrec
    rewrite [apply_eqRec (fun target _ =>
      (prepared.complex.faces[face.val]'face.isLt).hemisphere = target)]
    exact ⟨.inr rfl, trivial⟩
  · intro same
    unfold Eq.ndrec
    rewrite [apply_eqRec (fun target _ =>
      (prepared.complex.faces[face.val]'face.isLt).hemisphere = target)]
    exact ⟨.inl rfl, trivial⟩

/-- Following original sectors inside one face retains its same center at every step. -/
private theorem toBase_at_center (triangles : pairs.Triangles) (face : Fin prepared.complex.faces.length) :
    ∀ (number : Nat) (bound : number < curve.polynomial.natDegree + 1),
      CornerWalks.DualWalk.AtVertex (centerLabel (prepared.complex.faces[face.val]'face.isLt))
        (triangles.toBase face number bound) := by
  intro number
  induction number with
  | zero => intro bound; trivial
  | succ number previous =>
      intro bound
      exact (previous (Nat.lt_of_succ_lt bound)).append
        ((triangles.pairStep_at_center face ⟨number, by omega0⟩).append
          (triangles.nextStep_at_center face ⟨number, by omega0⟩))

/-- Both actual half-sector routes remain in the original center star. -/
private theorem insideFace_at_center (triangles : pairs.Triangles) (face : Fin prepared.complex.faces.length)
    (base : Fin (curve.polynomial.natDegree + 1)) (half : Fin 2) :
    CornerWalks.DualWalk.AtVertex (centerLabel (prepared.complex.faces[face.val]'face.isLt))
      (triangles.insideFace face base half) := by
  rcases half_cases half with rfl | rfl
  · exact triangles.toBase_at_center face base.val base.isLt
  · exact (triangles.toBase_at_center face base.val base.isLt).append (triangles.pairStep_at_center face base)

/-- Crossing the same actual first half edge stays in its original start-vertex star. -/
private theorem edgeCrossing_at_start (triangles : pairs.Triangles)
    (edge : Attachment.Edge sheets (curve.polynomial.natDegree + 1)) :
    CornerWalks.DualWalk.AtVertex (vertexLabel (prepared.components.edgeStart prepared.positions edge))
      (triangles.edgeCrossing edge) := ⟨.inl rfl, trivial⟩

/-- Crossing the same actual first half edge stays in its original midpoint star. -/
private theorem edgeCrossing_at_midpoint (triangles : pairs.Triangles)
    (edge : Attachment.Edge sheets (curve.polynomial.natDegree + 1)) :
    CornerWalks.DualWalk.AtVertex (midpointLabel edge) (triangles.edgeCrossing edge) := ⟨.inr rfl, trivial⟩

/-- The original local link label lies over its same retained branch or infinity component. -/
private theorem linkLabel_vertex (vertex : prepared.components.Vertex)
    (position : Fin (prepared.components.linkSize vertex)) :
    prepared.components.vertexAbove prepared.positions (prepared.vertexBase vertex)
      (prepared.components.linkLabel vertex position) = vertex := by
  cases vertex with
  | inl branch => rfl
  | inr component => exact prepared.components.infinityLink_vertex prepared.positions component position

/-- One retained local link turn is the same incoming-inverse and outgoing-forward sheet action. -/
private theorem linkLabel_forward (vertex : prepared.components.Vertex)
    (position : Fin (prepared.components.linkSize vertex)) :
    prepared.components.linkLabel vertex ((prepared.components.vertexLink prepared.lowers vertex).forward position) =
      (Ramified.Polygon.vertexLink (Nat.zero_lt_succ _) prepared.lowers.get (prepared.vertexBase vertex)).forward
        (prepared.components.linkLabel vertex position) := by
  cases vertex with
  | inl branch => rfl
  | inr component => exact prepared.components.infinityLink_forward prepared.lowers component position

/-- Every sheet above one actual old vertex has its saved local link position. -/
private theorem linkLabel_covers (vertex : prepared.components.Vertex) (sheet : Fin sheets)
    (same : prepared.components.vertexAbove prepared.positions (prepared.vertexBase vertex) sheet = vertex) :
    ∃ position : Fin (prepared.components.linkSize vertex), prepared.components.linkLabel vertex position = sheet := by
  cases vertex with
  | inl branch => exact ⟨sheet, rfl⟩
  | inr component =>
      have componentEq : (prepared.positions.get sheet).1 = component := Sum.inr.inj same
      have reading := prepared.positions.read_get sheet
      generalize retained : prepared.positions.get sheet = actual at componentEq reading
      rcases actual with ⟨savedComponent, position⟩
      change savedComponent = component at componentEq
      cases componentEq
      exact ⟨position, reading⟩

/-- Join consecutive retained sectors at their same original vertex, including cyclic wrap. -/
private def radialStep (triangles : pairs.Triangles) (face : Fin prepared.complex.faces.length)
    (base : Fin (curve.polynomial.natDegree + 1)) :
    StarPath triangles
      (vertexLabel (prepared.components.edgeFinish prepared.positions
        ((prepared.complex.faceBoundary (prepared.complex.faces[face.val]'face.isLt)).edgeAt base)))
      (prepared.triangleIndex face base 1)
      (prepared.triangleIndex face (Fin.Cyclic.Successor.cyclicSuccessor (Nat.zero_lt_succ _) base) 0) := by
  let original := prepared.complex.faces[face.val]'face.isLt
  let attachment := prepared.complex.faceBoundary original
  let edge := attachment.edgeAt base
  have joined := congrArg
    (vertexLabel (edges := sheets * (curve.polynomial.natDegree + 1)) (faces := sheets * 2))
      (attachment.continuous base)
  have firstRead := triangles.last_read face base
  have lastRead := triangles.first_read face (Fin.Cyclic.Successor.cyclicSuccessor (Nat.zero_lt_succ _) base)
  dsimp only at firstRead lastRead
  rewrite [← joined] at lastRead
  cases hemisphere : (prepared.complex.faces[face.val]'face.isLt).hemisphere with
  | upper =>
      rewrite [hemisphere] at firstRead lastRead
      refine ⟨.cons ⟨vertexLabel (prepared.components.edgeFinish prepared.positions edge), centerLabel original⟩
        ?_ ?_ (.nil _), ?_⟩
      · rewrite [firstRead]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rewrite [lastRead]
        exact List.mem_cons_self
      · dsimp only [CornerWalks.DualWalk.AtVertex]
        exact ⟨.inl rfl, trivial⟩
  | lower =>
      rewrite [hemisphere] at firstRead lastRead
      refine ⟨.cons ⟨centerLabel original, vertexLabel (prepared.components.edgeFinish prepared.positions edge)⟩
        ?_ ?_ (.nil _), ?_⟩
      · rewrite [firstRead]
        exact List.mem_cons_self
      · rewrite [lastRead]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · dsimp only [CornerWalks.DualWalk.AtVertex]
        exact ⟨.inr rfl, trivial⟩

/-- Cross the same retained second half of a lifted edge at its actual original terminal vertex. -/
private def lastEdgeCrossing (triangles : pairs.Triangles)
    (edge : Attachment.Edge sheets (curve.polynomial.natDegree + 1)) :
    StarPath triangles (vertexLabel (prepared.components.edgeFinish prepared.positions edge))
      (prepared.triangleIndex (prepared.facePosition ⟨.upper, edge.sheet⟩) edge.base 1)
      (prepared.triangleIndex
        (prepared.facePosition ⟨.lower, (prepared.lowers.get edge.base).backward edge.sheet⟩) edge.base 1) := by
  let first : Attachment.Face sheets := ⟨.upper, edge.sheet⟩
  let last : Attachment.Face sheets := ⟨.lower, (prepared.lowers.get edge.base).backward edge.sheet⟩
  have firstRead := triangles.last_read (prepared.facePosition first) edge.base
  have lastRead := triangles.last_read (prepared.facePosition last) edge.base
  dsimp only at firstRead lastRead
  rewrite [prepared.facePosition_read first] at firstRead
  rewrite [prepared.facePosition_read last] at lastRead
  have firstEdge : (prepared.complex.faceBoundary first).edgeAt edge.base = edge :=
    prepared.faceBoundary_edgeAt first edge.base
  have lastEdge : (prepared.complex.faceBoundary last).edgeAt edge.base = edge :=
    (prepared.faceBoundary_edgeAt last edge.base).trans
      (congrArg (Attachment.Edge.mk edge.base) ((prepared.lowers.get edge.base).forward_backward edge.sheet))
  rewrite [firstEdge] at firstRead
  rewrite [lastEdge] at lastRead
  refine ⟨.cons ⟨midpointLabel edge, vertexLabel (prepared.components.edgeFinish prepared.positions edge)⟩
    ?_ ?_ (.nil _), ?_⟩
  · rewrite [firstRead]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · rewrite [lastRead]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · dsimp only [CornerWalks.DualWalk.AtVertex]
    exact ⟨.inr rfl, trivial⟩

/-- Reverse the same retained route within its original vertex star. -/
private def StarPath.reverse {triangles : pairs.Triangles} {vertex : Fin prepared.triangleVertexCount}
    {first last : Fin prepared.triangleCount} (path : StarPath triangles vertex first last) :
    StarPath triangles vertex last first := ⟨path.val.reverse, path.property.reverse⟩

/-- Concatenate the same two retained routes through their common original vertex. -/
private def StarPath.append {triangles : pairs.Triangles} {vertex : Fin prepared.triangleVertexCount}
    {first middle last : Fin prepared.triangleCount}
    (left : StarPath triangles vertex first middle) (right : StarPath triangles vertex middle last) :
    StarPath triangles vertex first last := ⟨left.val.append right.val, left.property.append right.property⟩

/-- Re-encoding the actual flat triangle's original three bounded coordinates preserves its exact index. -/
private theorem triangleIndex_decode (prepared : curve.CellPreparation) (index : Fin prepared.triangleCount) :
    prepared.triangleIndex (divNat index) (divNat (modNat index)) (modNat (modNat index)) = index :=
  (congrArg (fun child => (divNat index).mkDivMod child)
    (Purelib.Data.Fin.mkDivMod_divNat_modNat (modNat index))).trans
      (Purelib.Data.Fin.mkDivMod_divNat_modNat index)

/-- Actual corner membership recovers the same retained center or noncentral node. -/
private theorem contains_node (triangles : pairs.Triangles) (index : Fin prepared.triangleCount)
    (node : prepared.LabelNode)
    (contains : CornerWalks.OrientedTriangle.ContainsVertex (triangles.get index).val (prepared.nodeLabel node)) :
    let face := prepared.complex.faces[(divNat index).val]'(divNat index).isLt
    let inner := prepared.innerNodes face (divNat (modNat index)) (modNat (modNat index))
    node = .inr (.inr face) ∨ node = inner.1 ∨ node = inner.2 := by
  have firstRead := congrArg OrientedEdge.start (triangles.edge_nodes index 0)
  have secondRead := congrArg OrientedEdge.finish (triangles.edge_nodes index 0)
  have thirdRead := congrArg OrientedEdge.start (triangles.edge_nodes index 2)
  rcases contains with first | second | third
  · exact .inl (prepared.nodeLabel_injective (first.trans firstRead))
  · exact .inr (.inl (prepared.nodeLabel_injective (second.trans secondRead)))
  · exact .inr (.inr (prepared.nodeLabel_injective (third.trans thirdRead)))

/-- Neither noncentral corner belongs to any original center block. -/
private theorem innerNodes_not_center (prepared : curve.CellPreparation) (face center : Attachment.Face sheets)
    (base : Fin (curve.polynomial.natDegree + 1)) (half : Fin 2) :
    Sum.inr (Sum.inr center) ≠ (prepared.innerNodes face base half).1 ∧
      Sum.inr (Sum.inr center) ≠ (prepared.innerNodes face base half).2 := by
  rcases face with ⟨hemisphere, lift⟩
  rcases half_cases half with rfl | rfl <;> cases hemisphere
  · exact ⟨fun same => Sum.inr_ne_inl same, fun same => Sum.inr_ne_inl (Sum.inr.inj same)⟩
  · exact ⟨fun same => Sum.inr_ne_inl (Sum.inr.inj same), fun same => Sum.inr_ne_inl same⟩
  · exact ⟨fun same => Sum.inr_ne_inl (Sum.inr.inj same), fun same => Sum.inr_ne_inl same⟩
  · exact ⟨fun same => Sum.inr_ne_inl same, fun same => Sum.inr_ne_inl (Sum.inr.inj same)⟩

/-- A center corner belongs only to triangles from its same original saved face. -/
private theorem center_contains (triangles : pairs.Triangles) (center : Attachment.Face sheets)
    (index : Fin prepared.triangleCount)
    (contains : CornerWalks.OrientedTriangle.ContainsVertex (triangles.get index).val (centerLabel center)) :
    prepared.complex.faces[(divNat index).val]'(divNat index).isLt = center := by
  rcases triangles.contains_node index (.inr (.inr center)) contains with same | same | same
  · exact (Sum.inr.inj (Sum.inr.inj same)).symm
  · exact ((innerNodes_not_center prepared _ center _ _).1 same).elim
  · exact ((innerNodes_not_center prepared _ center _ _).2 same).elim

/-- Read the retained center-star route at the original actual flat triangle index. -/
private def centerPath (triangles : pairs.Triangles) (index : Fin prepared.triangleCount) :
    StarPath triangles (centerLabel (prepared.complex.faces[(divNat index).val]'(divNat index).isLt))
      (prepared.triangleIndex (divNat index) 0 0) index :=
  Eq.mp (congrArg (fun target => StarPath triangles
    (centerLabel (prepared.complex.faces[(divNat index).val]'(divNat index).isLt))
      (prepared.triangleIndex (divNat index) 0 0) target) (triangleIndex_decode prepared index))
    ⟨triangles.insideFace (divNat index) (divNat (modNat index)) (modNat (modNat index)),
      triangles.insideFace_at_center _ _ _⟩

/-- Every two original triangles incident to one saved center are connected inside that same center star. -/
private theorem center_paths (triangles : pairs.Triangles) (center : Attachment.Face sheets)
    (first last : Fin prepared.triangleCount)
    (firstAt : CornerWalks.OrientedTriangle.ContainsVertex (triangles.get first).val (centerLabel center))
    (lastAt : CornerWalks.OrientedTriangle.ContainsVertex (triangles.get last).val (centerLabel center)) :
    Nonempty (StarPath triangles (centerLabel center) first last) := by
  have firstFace := triangles.center_contains center first firstAt
  have lastFace := triangles.center_contains center last lastAt
  have positions : divNat first = divNat last := (prepared.facePosition_get (divNat first)).symm.trans
    ((congrArg prepared.facePosition (firstFace.trans lastFace.symm)).trans
      (prepared.facePosition_get (divNat last)))
  have lastRoute : StarPath triangles
      (centerLabel (prepared.complex.faces[(divNat first).val]'(divNat first).isLt))
      (prepared.triangleIndex (divNat first) 0 0) last :=
    Eq.mp (congrArg (fun position : Fin prepared.complex.faces.length => StarPath triangles
      (centerLabel (prepared.complex.faces[position.val]'position.isLt))
        (prepared.triangleIndex position 0 0) last) positions.symm) (triangles.centerPath last)
  have joined := (triangles.centerPath first).reverse.append lastRoute
  exact ⟨Eq.mp (congrArg (fun center => StarPath triangles (centerLabel center) first last) firstFace) joined⟩

/-- A midpoint in either noncentral corner identifies its complete same original lifted edge. -/
private theorem innerNodes_midpoint (prepared : curve.CellPreparation) (face : Attachment.Face sheets)
    (base : Fin (curve.polynomial.natDegree + 1)) (half : Fin 2)
    (edge : Attachment.Edge sheets (curve.polynomial.natDegree + 1))
    (contains : Sum.inr (Sum.inl edge) = (prepared.innerNodes face base half).1 ∨
      Sum.inr (Sum.inl edge) = (prepared.innerNodes face base half).2) :
    (prepared.complex.faceBoundary face).edgeAt base = edge := by
  rcases face with ⟨hemisphere, lift⟩
  rcases half_cases half with rfl | rfl <;> cases hemisphere
  · rcases contains with same | same
    · exact (Sum.inr_ne_inl same).elim
    · exact (Sum.inl.inj (Sum.inr.inj same)).symm
  · rcases contains with same | same
    · exact (Sum.inl.inj (Sum.inr.inj same)).symm
    · exact (Sum.inr_ne_inl same).elim
  · rcases contains with same | same
    · exact (Sum.inl.inj (Sum.inr.inj same)).symm
    · exact (Sum.inr_ne_inl same).elim
  · rcases contains with same | same
    · exact (Sum.inr_ne_inl same).elim
    · exact (Sum.inl.inj (Sum.inr.inj same)).symm

/-- A midpoint corner has the same complete lifted edge in its actual retained face attachment. -/
private theorem midpoint_contains (triangles : pairs.Triangles)
    (edge : Attachment.Edge sheets (curve.polynomial.natDegree + 1)) (index : Fin prepared.triangleCount)
    (contains : CornerWalks.OrientedTriangle.ContainsVertex (triangles.get index).val (midpointLabel edge)) :
    (prepared.complex.faceBoundary (prepared.complex.faces[(divNat index).val]'(divNat index).isLt)).edgeAt
      (divNat (modNat index)) = edge := by
  rcases triangles.contains_node index (.inr (.inl edge)) contains with same | remaining
  · exact (Sum.inl_ne_inr (Sum.inr.inj same)).elim
  · exact innerNodes_midpoint prepared _ _ _ edge remaining

/-- A complete lifted edge has exactly its original upper and matched lower face occurrences. -/
private theorem face_edge_occurrences (prepared : curve.CellPreparation) (face : Attachment.Face sheets)
    (base : Fin (curve.polynomial.natDegree + 1))
    (edge : Attachment.Edge sheets (curve.polynomial.natDegree + 1))
    (same : (prepared.complex.faceBoundary face).edgeAt base = edge) :
    base = edge.base ∧ (face = Attachment.Face.mk .upper edge.sheet ∨
      face = Attachment.Face.mk .lower ((prepared.lowers.get edge.base).backward edge.sheet)) := by
  have reading := (prepared.faceBoundary_edgeAt face base).symm.trans same
  have baseEq := congrArg Attachment.Edge.base reading
  have sheetEq := congrArg Attachment.Edge.sheet reading
  dsimp only at baseEq
  cases baseEq
  refine ⟨rfl, ?_⟩
  rcases face with ⟨hemisphere, lift⟩
  cases hemisphere with
  | upper => exact .inl (congrArg (Attachment.Face.mk .upper) sheetEq)
  | lower =>
      exact .inr (congrArg (Attachment.Face.mk .lower)
        (((prepared.lowers.get edge.base).backward_forward lift).symm.trans
          (congrArg (prepared.lowers.get edge.base).backward sheetEq)))

/-- Either retained half joins its same first half through the original midpoint diagonal. -/
private def midpointToFirst (triangles : pairs.Triangles) (face : Fin prepared.complex.faces.length)
    (base : Fin (curve.polynomial.natDegree + 1)) (half : Fin 2) :
    StarPath triangles
      (midpointLabel ((prepared.complex.faceBoundary (prepared.complex.faces[face.val]'face.isLt)).edgeAt base))
      (prepared.triangleIndex face base half) (prepared.triangleIndex face base 0) := by
  if zero : half.val = 0 then
    have same : half = 0 := Fin.ext zero
    subst half
    exact ⟨.nil _, trivial⟩
  else
    have same : half = 1 := Fin.ext (by have bound := half.isLt; omega0)
    subst half
    exact ⟨(triangles.pairStep face base).reverse, (triangles.pairStep_at_midpoint face base).reverse⟩

/-- Four original half-sector occurrences of one midpoint join its same retained upper first half. -/
private theorem midpoint_sector_path (triangles : pairs.Triangles) (face : Attachment.Face sheets)
    (base : Fin (curve.polynomial.natDegree + 1)) (half : Fin 2)
    (edge : Attachment.Edge sheets (curve.polynomial.natDegree + 1))
    (same : (prepared.complex.faceBoundary face).edgeAt base = edge) :
    Nonempty (StarPath triangles (midpointLabel edge)
      (prepared.triangleIndex (prepared.facePosition face) base half)
      (prepared.triangleIndex (prepared.facePosition ⟨.upper, edge.sheet⟩) edge.base 0)) := by
  have stored : (prepared.complex.faceBoundary
      (prepared.complex.faces[(prepared.facePosition face).val]'(prepared.facePosition face).isLt)).edgeAt base =
      edge :=
    (congrArg (fun original => (prepared.complex.faceBoundary original).edgeAt base)
      (prepared.facePosition_read face)).trans same
  have localRoute := Eq.mp (congrArg (fun actual => StarPath triangles (midpointLabel actual)
    (prepared.triangleIndex (prepared.facePosition face) base half)
      (prepared.triangleIndex (prepared.facePosition face) base 0)) stored)
    (triangles.midpointToFirst (prepared.facePosition face) base half)
  have occurrences := face_edge_occurrences prepared face base edge same
  rcases occurrences with ⟨baseEq, upper | lower⟩
  · cases baseEq
    cases upper
    exact ⟨localRoute⟩
  · cases baseEq
    cases lower
    exact ⟨localRoute.append
      ⟨(triangles.edgeCrossing edge).reverse, (triangles.edgeCrossing_at_midpoint edge).reverse⟩⟩

/-- The original face-position readback and original product decoder recover the same flat triangle index. -/
private theorem triangleIndex_position_decode (prepared : curve.CellPreparation) (index : Fin prepared.triangleCount) :
    prepared.triangleIndex
      (prepared.facePosition (prepared.complex.faces[(divNat index).val]'(divNat index).isLt))
      (divNat (modNat index)) (modNat (modNat index)) = index :=
  (congrArg (fun face => prepared.triangleIndex face (divNat (modNat index)) (modNat (modNat index)))
    (prepared.facePosition_get (divNat index))).trans (triangleIndex_decode prepared index)

/-- Every actual midpoint corner joins its same retained upper half through the four original occurrences. -/
private theorem midpoint_path (triangles : pairs.Triangles)
    (edge : Attachment.Edge sheets (curve.polynomial.natDegree + 1)) (index : Fin prepared.triangleCount)
    (contains : CornerWalks.OrientedTriangle.ContainsVertex (triangles.get index).val (midpointLabel edge)) :
    Nonempty (StarPath triangles (midpointLabel edge) index
      (prepared.triangleIndex (prepared.facePosition ⟨.upper, edge.sheet⟩) edge.base 0)) := by
  obtain ⟨route⟩ := triangles.midpoint_sector_path _ _ _ edge (triangles.midpoint_contains edge index contains)
  exact ⟨Eq.mp (congrArg (fun first => StarPath triangles (midpointLabel edge) first
    (prepared.triangleIndex (prepared.facePosition ⟨.upper, edge.sheet⟩) edge.base 0))
      (triangleIndex_position_decode prepared index)) route⟩

/-- Every two original triangles at one complete lifted-edge midpoint lie in that same midpoint star. -/
private theorem midpoint_paths (triangles : pairs.Triangles)
    (edge : Attachment.Edge sheets (curve.polynomial.natDegree + 1)) (first last : Fin prepared.triangleCount)
    (firstAt : CornerWalks.OrientedTriangle.ContainsVertex (triangles.get first).val (midpointLabel edge))
    (lastAt : CornerWalks.OrientedTriangle.ContainsVertex (triangles.get last).val (midpointLabel edge)) :
    Nonempty (StarPath triangles (midpointLabel edge) first last) := by
  obtain ⟨firstRoute⟩ := triangles.midpoint_path edge first firstAt
  obtain ⟨lastRoute⟩ := triangles.midpoint_path edge last lastAt
  exact ⟨firstRoute.append lastRoute.reverse⟩

/-- Transport only the retained star vertex along an exact original label readback. -/
private def StarPath.at {triangles : pairs.Triangles} {first last : Fin prepared.triangleCount}
    {vertex target : Fin prepared.triangleVertexCount} (path : StarPath triangles vertex first last)
    (same : vertex = target) : StarPath triangles target first last :=
  Eq.mp (congrArg (fun vertex => StarPath triangles vertex first last) same) path

/-- Transport only the two original bounded endpoints of a retained star route. -/
private def StarPath.cast {triangles : pairs.Triangles} {vertex : Fin prepared.triangleVertexCount}
    {first last targetFirst targetLast : Fin prepared.triangleCount}
    (path : StarPath triangles vertex first last) (firstEq : first = targetFirst) (lastEq : last = targetLast) :
    StarPath triangles vertex targetFirst targetLast :=
  Eq.mp (congrArg₂ (fun first last => StarPath triangles vertex first last) firstEq lastEq) path

/-- Read one original edge through the same arithmetic face occurrence and saved face attachment. -/
private theorem facePosition_edgeAt (prepared : curve.CellPreparation) (face : Attachment.Face sheets)
    (base : Fin (curve.polynomial.natDegree + 1)) :
    (prepared.complex.faceBoundary
      (prepared.complex.faces[(prepared.facePosition face).val]'(prepared.facePosition face).isLt)).edgeAt base =
      ⟨base, Ramified.Polygon.faceSheet prepared.lowers.get face base⟩ :=
  (congrArg (fun face => (prepared.complex.faceBoundary face).edgeAt base)
    (prepared.facePosition_read face)).trans (prepared.faceBoundary_edgeAt face base)

/-- Read the same retained upper first-half triangle at one original base and sheet. -/
private def upperFirst (prepared : curve.CellPreparation) (base : Fin (curve.polynomial.natDegree + 1))
    (sheet : Fin sheets) : Fin prepared.triangleCount :=
  prepared.triangleIndex (prepared.facePosition ⟨.upper, sheet⟩) base 0

/-- One original incoming-inverse and outgoing-forward link turn stays in the same old-vertex star. -/
private theorem upper_turn (triangles : pairs.Triangles)
    (base : Fin (curve.polynomial.natDegree + 1)) (sheet : Fin sheets) :
    Nonempty (StarPath triangles (vertexLabel (prepared.components.vertexAbove prepared.positions base sheet))
      (upperFirst prepared base sheet)
      (upperFirst prepared base
        ((Ramified.Polygon.vertexLink (Nat.zero_lt_succ _) prepared.lowers.get base).forward sheet))) := by
  let previous := Fin.Cyclic.Predecessor.cyclicPredecessor (Nat.zero_lt_succ _) base
  let incoming := (prepared.lowers.get previous).backward sheet
  let next := (prepared.lowers.get base).forward incoming
  let upper : Attachment.Face sheets := ⟨.upper, sheet⟩
  let lower : Attachment.Face sheets := ⟨.lower, incoming⟩
  let edge : Attachment.Edge sheets (curve.polynomial.natDegree + 1) := ⟨previous, sheet⟩
  let outgoing : Attachment.Edge sheets (curve.polynomial.natDegree + 1) := ⟨base, next⟩
  let vertex := prepared.components.vertexAbove prepared.positions base sheet
  have successor := Fin.Cyclic.Successor.successor_predecessor (Nat.zero_lt_succ _) base
  have finishEq : prepared.components.edgeFinish prepared.positions edge = vertex :=
    congrArg (fun base => prepared.components.vertexAbove prepared.positions base sheet) successor
  have upperEdge : (prepared.complex.faceBoundary
      (prepared.complex.faces[(prepared.facePosition upper).val]'(prepared.facePosition upper).isLt)).edgeAt previous =
      edge := facePosition_edgeAt prepared upper previous
  have lowerEdge : (prepared.complex.faceBoundary
      (prepared.complex.faces[(prepared.facePosition lower).val]'(prepared.facePosition lower).isLt)).edgeAt previous =
      edge := (facePosition_edgeAt prepared lower previous).trans
        (congrArg (Attachment.Edge.mk previous) ((prepared.lowers.get previous).forward_backward sheet))
  have upperVertex := (congrArg (prepared.components.edgeFinish prepared.positions) upperEdge).trans finishEq
  have lowerVertex := (congrArg (prepared.components.edgeFinish prepared.positions) lowerEdge).trans finishEq
  have upperRadial := (triangles.radialStep (prepared.facePosition upper) previous).at
    (congrArg (vertexLabel (edges := sheets * (curve.polynomial.natDegree + 1)) (faces := sheets * 2)) upperVertex)
  have lowerRadial := (triangles.radialStep (prepared.facePosition lower) previous).at
    (congrArg (vertexLabel (edges := sheets * (curve.polynomial.natDegree + 1)) (faces := sheets * 2)) lowerVertex)
  have firstRoute := upperRadial.cast rfl
    (congrArg (fun base => prepared.triangleIndex (prepared.facePosition upper) base 0) successor)
  have secondRoute := (triangles.lastEdgeCrossing edge).at
    (congrArg (vertexLabel (edges := sheets * (curve.polynomial.natDegree + 1)) (faces := sheets * 2)) finishEq)
  have thirdRoute := lowerRadial.cast rfl
    (congrArg (fun base => prepared.triangleIndex (prepared.facePosition lower) base 0) successor)
  let attachment := prepared.complex.faceBoundary
    (prepared.complex.faces[(prepared.facePosition lower).val]'(prepared.facePosition lower).isLt)
  have outRead : attachment.edgeAt base = outgoing := facePosition_edgeAt prepared lower base
  have joined : prepared.components.edgeStart prepared.positions (attachment.edgeAt base) = vertex :=
    (congrArg (fun base => prepared.components.edgeStart prepared.positions (attachment.edgeAt base))
      successor).symm.trans
      ((attachment.continuous previous).symm.trans lowerVertex)
  have outVertex : prepared.components.edgeStart prepared.positions outgoing = vertex :=
    (congrArg (prepared.components.edgeStart prepared.positions) outRead).symm.trans joined
  have fourthRoute : StarPath triangles (vertexLabel vertex)
      (prepared.triangleIndex (prepared.facePosition lower) base 0) (upperFirst prepared base next) :=
    (StarPath.at (⟨(triangles.edgeCrossing outgoing).reverse,
      (triangles.edgeCrossing_at_start outgoing).reverse⟩ : StarPath triangles
        (vertexLabel (prepared.components.edgeStart prepared.positions outgoing)) _ _)
          (congrArg (vertexLabel (edges := sheets * (curve.polynomial.natDegree + 1))
            (faces := sheets * 2)) outVertex)).cast
            (congrArg (fun sheet => prepared.triangleIndex (prepared.facePosition ⟨.lower, sheet⟩) base 0)
              ((prepared.lowers.get base).backward_forward incoming)) rfl
  exact ⟨firstRoute.reverse.append (secondRoute.append (thirdRoute.append fourthRoute))⟩

/-- An old vertex in either noncentral corner identifies its same original half-edge endpoint. -/
private theorem innerNodes_vertex (prepared : curve.CellPreparation) (face : Attachment.Face sheets)
    (base : Fin (curve.polynomial.natDegree + 1)) (half : Fin 2) (vertex : prepared.components.Vertex)
    (contains : Sum.inl vertex = (prepared.innerNodes face base half).1 ∨
      Sum.inl vertex = (prepared.innerNodes face base half).2) :
    if half.val = 0 then vertex = prepared.components.edgeStart prepared.positions
      ((prepared.complex.faceBoundary face).edgeAt base)
    else vertex = prepared.components.edgeFinish prepared.positions
      ((prepared.complex.faceBoundary face).edgeAt base) := by
  rcases face with ⟨hemisphere, lift⟩
  rcases half_cases half with rfl | rfl <;> cases hemisphere
  · rcases contains with same | same
    · exact Sum.inl.inj same
    · exact (Sum.inl_ne_inr same).elim
  · rcases contains with same | same
    · exact (Sum.inl_ne_inr same).elim
    · exact Sum.inl.inj same
  · rcases contains with same | same
    · exact (Sum.inl_ne_inr same).elim
    · exact Sum.inl.inj same
  · rcases contains with same | same
    · exact Sum.inl.inj same
    · exact (Sum.inl_ne_inr same).elim

/-- An original vertex corner reads its same saved attaching endpoint in the actual half sector. -/
private theorem vertex_contains (triangles : pairs.Triangles) (vertex : prepared.components.Vertex)
    (index : Fin prepared.triangleCount)
    (contains : CornerWalks.OrientedTriangle.ContainsVertex (triangles.get index).val (vertexLabel vertex)) :
    let face := prepared.complex.faces[(divNat index).val]'(divNat index).isLt
    let edge := (prepared.complex.faceBoundary face).edgeAt (divNat (modNat index))
    if (modNat (modNat index)).val = 0 then vertex = prepared.components.edgeStart prepared.positions edge
    else vertex = prepared.components.edgeFinish prepared.positions edge := by
  rcases triangles.contains_node index (.inl vertex) contains with same | remaining
  · exact (Sum.inl_ne_inr same).elim
  · exact innerNodes_vertex prepared _ _ _ vertex remaining

/-- Every old-vertex half sector joins its same outgoing first half and preserves that endpoint reading. -/
private theorem vertex_to_outgoing (triangles : pairs.Triangles) (face : Fin prepared.complex.faces.length)
    (base : Fin (curve.polynomial.natDegree + 1)) (half : Fin 2) (vertex : prepared.components.Vertex)
    (atVertex : if half.val = 0 then vertex = prepared.components.edgeStart prepared.positions
      ((prepared.complex.faceBoundary (prepared.complex.faces[face.val]'face.isLt)).edgeAt base)
    else vertex = prepared.components.edgeFinish prepared.positions
      ((prepared.complex.faceBoundary (prepared.complex.faces[face.val]'face.isLt)).edgeAt base)) :
    prepared.components.edgeStart prepared.positions
      ((prepared.complex.faceBoundary (prepared.complex.faces[face.val]'face.isLt)).edgeAt
        (prepared.vertexBase vertex)) = vertex ∧
      Nonempty (StarPath triangles (vertexLabel vertex) (prepared.triangleIndex face base half)
        (prepared.triangleIndex face (prepared.vertexBase vertex) 0)) := by
  let attachment := prepared.complex.faceBoundary (prepared.complex.faces[face.val]'face.isLt)
  let edge := attachment.edgeAt base
  rcases half_cases half with rfl | rfl
  · change vertex = prepared.components.edgeStart prepared.positions edge at atVertex
    have baseEq : base = prepared.vertexBase vertex := (attachment.followsBase base).symm.trans
      ((prepared.vertexBase_vertexAbove edge.base edge.sheet).symm.trans
        (congrArg prepared.vertexBase atVertex.symm))
    have source := (congrArg (fun base => prepared.components.edgeStart prepared.positions (attachment.edgeAt base))
      baseEq).symm.trans atVertex.symm
    let identity : StarPath triangles (vertexLabel vertex)
        (prepared.triangleIndex face base 0) (prepared.triangleIndex face base 0) := ⟨.nil _, trivial⟩
    exact ⟨source, ⟨identity.cast rfl
      (congrArg (fun base => prepared.triangleIndex face base 0) baseEq)⟩⟩
  · change vertex = prepared.components.edgeFinish prepared.positions edge at atVertex
    have baseEq : Fin.Cyclic.Successor.cyclicSuccessor (Nat.zero_lt_succ _) base = prepared.vertexBase vertex :=
      (congrArg (Fin.Cyclic.Successor.cyclicSuccessor (Nat.zero_lt_succ _))
        (attachment.followsBase base)).symm.trans
        ((prepared.vertexBase_vertexAbove
          (Fin.Cyclic.Successor.cyclicSuccessor (Nat.zero_lt_succ _) edge.base) edge.sheet).symm.trans
            (congrArg prepared.vertexBase atVertex.symm))
    have source := (congrArg (fun base => prepared.components.edgeStart prepared.positions (attachment.edgeAt base))
      baseEq).symm.trans ((attachment.continuous base).symm.trans atVertex.symm)
    have route := (triangles.radialStep face base).at
      (congrArg (vertexLabel (edges := sheets * (curve.polynomial.natDegree + 1)) (faces := sheets * 2)) atVertex.symm)
    exact ⟨source, ⟨route.cast rfl (congrArg (fun base => prepared.triangleIndex face base 0) baseEq)⟩⟩

/-- The same outgoing first half joins its actual upper face through the retained lower matching. -/
private theorem outgoing_upper_path (triangles : pairs.Triangles) (face : Attachment.Face sheets)
    (base : Fin (curve.polynomial.natDegree + 1)) (vertex : prepared.components.Vertex)
    (atVertex : prepared.components.edgeStart prepared.positions ((prepared.complex.faceBoundary face).edgeAt base) =
      vertex) :
    ∃ sheet : Fin sheets, prepared.components.vertexAbove prepared.positions base sheet = vertex ∧
      Nonempty (StarPath triangles (vertexLabel vertex) (prepared.triangleIndex (prepared.facePosition face) base 0)
        (upperFirst prepared base sheet)) := by
  have reading := (congrArg (prepared.components.edgeStart prepared.positions)
    (prepared.faceBoundary_edgeAt face base)).symm.trans atVertex
  rcases face with ⟨hemisphere, lift⟩
  cases hemisphere with
  | upper => exact ⟨lift, reading, ⟨⟨.nil _, trivial⟩⟩⟩
  | lower =>
      let sheet := (prepared.lowers.get base).forward lift
      let edge : Attachment.Edge sheets (curve.polynomial.natDegree + 1) := ⟨base, sheet⟩
      have route : StarPath triangles (vertexLabel vertex)
          (prepared.triangleIndex (prepared.facePosition ⟨.lower, lift⟩) base 0)
          (upperFirst prepared base sheet) :=
        (StarPath.at (⟨(triangles.edgeCrossing edge).reverse,
          (triangles.edgeCrossing_at_start edge).reverse⟩ : StarPath triangles
            (vertexLabel (prepared.components.edgeStart prepared.positions edge)) _ _)
              (congrArg (vertexLabel (edges := sheets * (curve.polynomial.natDegree + 1))
                (faces := sheets * 2)) reading)).cast
                  (congrArg (fun lift => prepared.triangleIndex (prepared.facePosition ⟨.lower, lift⟩) base 0)
                    ((prepared.lowers.get base).backward_forward lift)) rfl
      exact ⟨sheet, reading, ⟨route⟩⟩

/-- Every actual old-vertex corner joins an original upper flag above that same saved vertex. -/
private theorem vertex_path (triangles : pairs.Triangles) (vertex : prepared.components.Vertex)
    (index : Fin prepared.triangleCount)
    (contains : CornerWalks.OrientedTriangle.ContainsVertex (triangles.get index).val (vertexLabel vertex)) :
    ∃ sheet : Fin sheets,
      prepared.components.vertexAbove prepared.positions (prepared.vertexBase vertex) sheet = vertex ∧
        Nonempty (StarPath triangles (vertexLabel vertex) index
          (upperFirst prepared (prepared.vertexBase vertex) sheet)) := by
  let face := divNat index
  let original := prepared.complex.faces[face.val]'face.isLt
  have outgoing := triangles.vertex_to_outgoing face (divNat (modNat index)) (modNat (modNat index))
    vertex (triangles.vertex_contains vertex index contains)
  obtain ⟨sheet, source, ⟨lastRoute⟩⟩ :=
    triangles.outgoing_upper_path original (prepared.vertexBase vertex) vertex outgoing.1
  obtain ⟨firstRoute⟩ := outgoing.2
  have actualFirst := firstRoute.cast (triangleIndex_decode prepared index) rfl
  have actualLast := lastRoute.cast
    (congrArg (fun face => prepared.triangleIndex face (prepared.vertexBase vertex) 0)
      (prepared.facePosition_get face)) rfl
  exact ⟨sheet, source, ⟨actualFirst.append actualLast⟩⟩

/-- Read the same original upper triangle at a retained local vertex-link position. -/
private def flagTriangle (prepared : curve.CellPreparation) (vertex : prepared.components.Vertex)
    (position : Fin (prepared.components.linkSize vertex)) : Fin prepared.triangleCount :=
  upperFirst prepared (prepared.vertexBase vertex) (prepared.components.linkLabel vertex position)

/-- One same saved local link turn stays in the actual old-vertex star. -/
private theorem flag_step (triangles : pairs.Triangles) (vertex : prepared.components.Vertex)
    (position : Fin (prepared.components.linkSize vertex)) :
    Nonempty (StarPath triangles (vertexLabel vertex) (flagTriangle prepared vertex position)
      (flagTriangle prepared vertex ((prepared.components.vertexLink prepared.lowers vertex).forward position))) := by
  obtain ⟨route⟩ := triangles.upper_turn (prepared.vertexBase vertex) (prepared.components.linkLabel vertex position)
  have actual := route.at (congrArg
    (vertexLabel (edges := sheets * (curve.polynomial.natDegree + 1)) (faces := sheets * 2))
      (linkLabel_vertex vertex position))
  exact ⟨actual.cast rfl
    (congrArg (upperFirst prepared (prepared.vertexBase vertex)) (linkLabel_forward vertex position).symm)⟩

/-- Follow the original local link finitely without leaving the same actual old-vertex star. -/
private theorem flag_iterate (triangles : pairs.Triangles) (vertex : prepared.components.Vertex)
    (position : Fin (prepared.components.linkSize vertex)) :
    ∀ steps : Nat, Nonempty (StarPath triangles (vertexLabel vertex) (flagTriangle prepared vertex position)
      (flagTriangle prepared vertex (Bijection.iterateForward (prepared.components.vertexLink prepared.lowers vertex)
        steps position))) := by
  intro steps
  induction steps with
  | zero => exact ⟨⟨.nil _, trivial⟩⟩
  | succ steps previous =>
      obtain ⟨firstRoute⟩ := previous
      obtain ⟨lastRoute⟩ := triangles.flag_step vertex
        (Bijection.iterateForward (prepared.components.vertexLink prepared.lowers vertex) steps position)
      exact ⟨firstRoute.append lastRoute⟩

/-- The original single-cycle law joins every two saved local flags at their actual vertex. -/
private theorem flag_paths (triangles : pairs.Triangles) (vertex : prepared.components.Vertex)
    (first last : Fin (prepared.components.linkSize vertex)) :
    Nonempty (StarPath triangles (vertexLabel vertex) (flagTriangle prepared vertex first)
      (flagTriangle prepared vertex last)) := by
  obtain ⟨steps, same⟩ := (prepared.components.vertexLink_isSingleCycle prepared.lowers vertex).reaches first last
  obtain ⟨route⟩ := triangles.flag_iterate vertex first steps.val
  exact ⟨route.cast rfl (congrArg (flagTriangle prepared vertex) same)⟩

/-- All actual triangles at one old branch or saved infinity component lie in its same original vertex star. -/
private theorem vertex_paths (triangles : pairs.Triangles) (vertex : prepared.components.Vertex)
    (first last : Fin prepared.triangleCount)
    (firstAt : CornerWalks.OrientedTriangle.ContainsVertex (triangles.get first).val (vertexLabel vertex))
    (lastAt : CornerWalks.OrientedTriangle.ContainsVertex (triangles.get last).val (vertexLabel vertex)) :
    Nonempty (StarPath triangles (vertexLabel vertex) first last) := by
  obtain ⟨firstSheet, firstVertex, ⟨firstRoute⟩⟩ := triangles.vertex_path vertex first firstAt
  obtain ⟨lastSheet, lastVertex, ⟨lastRoute⟩⟩ := triangles.vertex_path vertex last lastAt
  obtain ⟨firstFlag, firstReading⟩ := linkLabel_covers vertex firstSheet firstVertex
  obtain ⟨lastFlag, lastReading⟩ := linkLabel_covers vertex lastSheet lastVertex
  obtain ⟨middle⟩ := triangles.flag_paths vertex firstFlag lastFlag
  have actualMiddle := middle.cast
    (congrArg (upperFirst prepared (prepared.vertexBase vertex)) firstReading)
    (congrArg (upperFirst prepared (prepared.vertexBase vertex)) lastReading)
  exact ⟨firstRoute.append (actualMiddle.append lastRoute.reverse)⟩

/-- Every bounded original label reads one same vertex, complete lifted-edge midpoint or face center. -/
private theorem nodeLabel_surjective (prepared : curve.CellPreparation) (index : Fin prepared.triangleVertexCount) :
    ∃ node : prepared.LabelNode, prepared.nodeLabel node = index := by
  have positive : 0 < sheets := Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo
  rcases Purelib.Data.Fin.addCases_split
      (leftSize := curve.polynomial.natDegree + prepared.components.components.length)
      (rightSize := sheets * (curve.polynomial.natDegree + 1) + sheets * 2) index with
    ⟨old, same⟩ | ⟨new, same⟩
  · cases same
    rcases Purelib.Data.Fin.addCases_split old with ⟨branch, same⟩ | ⟨component, same⟩
    · cases same
      exact ⟨.inl (.inl branch), rfl⟩
    · cases same
      exact ⟨.inl (.inr component), rfl⟩
  · cases same
    rcases Purelib.Data.Fin.addCases_split new with ⟨midpoint, same⟩ | ⟨center, same⟩
    · cases same
      refine ⟨.inr (.inl ⟨Code.first positive midpoint, Code.second positive midpoint⟩), ?_⟩
      exact congrArg (fun code : Fin (sheets * (curve.polynomial.natDegree + 1)) =>
        Fin.natAdd (curve.polynomial.natDegree + prepared.components.components.length)
          (code.castAdd (sheets * 2))) (Code.encode_decode positive midpoint)
    · cases same
      rcases half_cases (Code.first positive center) with first | last
      · refine ⟨.inr (.inr ⟨.upper, Code.second positive center⟩), ?_⟩
        have code : Code.encode (hemisphereIndex .upper) (Code.second positive center) = center :=
          (congrArg (fun first : Fin 2 => Code.encode first (Code.second positive center)) first).symm.trans
            (Code.encode_decode positive center)
        exact congrArg (fun code : Fin (sheets * 2) =>
          Fin.natAdd (curve.polynomial.natDegree + prepared.components.components.length)
            (Fin.natAdd (sheets * (curve.polynomial.natDegree + 1)) code)) code
      · refine ⟨.inr (.inr ⟨.lower, Code.second positive center⟩), ?_⟩
        have code : Code.encode (hemisphereIndex .lower) (Code.second positive center) = center :=
          (congrArg (fun last : Fin 2 => Code.encode last (Code.second positive center)) last).symm.trans
            (Code.encode_decode positive center)
        exact congrArg (fun code : Fin (sheets * 2) =>
          Fin.natAdd (curve.polynomial.natDegree + prepared.components.components.length)
            (Fin.natAdd (sheets * (curve.polynomial.natDegree + 1)) code)) code

/-- The same retained triangle bank has connected original vertex stars.

Center stars follow the original sectors, midpoint stars use the same
four half sectors, and old-vertex stars follow the actual cached local
link cycle. Each saved infinity component keeps its own nonempty cycle,
including length-one components and degree-one digons.
-/
theorem vertex_connection (triangles : pairs.Triangles) :
    Nonempty (CornerWalks.VertexConnection (fun index => (triangles.get index).val)) := by
  apply CornerWalks.connection_exists
  intro vertex first last firstAt lastAt
  obtain ⟨node, reading⟩ := nodeLabel_surjective prepared vertex
  have firstPresent := (congrArg (fun vertex =>
    CornerWalks.OrientedTriangle.ContainsVertex (triangles.get first).val vertex) reading).mpr firstAt
  have lastPresent := (congrArg (fun vertex =>
    CornerWalks.OrientedTriangle.ContainsVertex (triangles.get last).val vertex) reading).mpr lastAt
  have available : Nonempty (StarPath triangles (prepared.nodeLabel node) first last) := by
    cases node with
    | inl original => exact triangles.vertex_paths original first last firstPresent lastPresent
    | inr node =>
        cases node with
        | inl edge => exact triangles.midpoint_paths edge first last firstPresent lastPresent
        | inr face => exact triangles.center_paths face first last firstPresent lastPresent
  exact (congrArg (fun vertex => Nonempty (StarPath triangles vertex first last)) reading).mp available

/-- Every original old vertex, lifted-edge midpoint and hemisphere center occurs in the same saved triangle bank.

An old vertex uses a flag of its original nonempty local link. A midpoint
uses its original upper half-sector, and a center uses its original first
sector. No unused allocation slot or additional vertex is counted.
-/
theorem vertex_occurs (triangles : pairs.Triangles) (vertex : Fin prepared.triangleVertexCount) :
    ∃ index, CornerWalks.OrientedTriangle.ContainsVertex (triangles.get index).val vertex := by
  obtain ⟨node, reading⟩ := nodeLabel_surjective prepared vertex
  apply (congrArg (fun vertex => ∃ index,
    CornerWalks.OrientedTriangle.ContainsVertex (triangles.get index).val vertex) reading).mp
  cases node with
  | inl original =>
      have positive : 0 < prepared.components.linkSize original := by
        cases original with
        | inl branch => exact Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo
        | inr component => exact (prepared.components.component component).2.labels_positive
      let position : Fin (prepared.components.linkSize original) := ⟨0, positive⟩
      let sheet := prepared.components.linkLabel original position
      let face : Attachment.Face sheets := ⟨.upper, sheet⟩
      let base := prepared.vertexBase original
      refine ⟨prepared.triangleIndex (prepared.facePosition face) base 0, ?_⟩
      have read := triangles.first_read (prepared.facePosition face) base
      dsimp only at read
      rewrite [prepared.facePosition_read face] at read
      have edge : (prepared.complex.faceBoundary face).edgeAt base = ⟨base, sheet⟩ :=
        prepared.faceBoundary_edgeAt face base
      rewrite [edge] at read
      rewrite [read]
      have source := linkLabel_vertex (prepared := prepared) original position
      exact .inr (.inl (congrArg
        (vertexLabel (edges := sheets * (curve.polynomial.natDegree + 1)) (faces := sheets * 2)) source).symm)
  | inr node =>
      cases node with
      | inl edge =>
          let face : Attachment.Face sheets := ⟨.upper, edge.sheet⟩
          refine ⟨prepared.triangleIndex (prepared.facePosition face) edge.base 0, ?_⟩
          have read := triangles.first_read (prepared.facePosition face) edge.base
          dsimp only at read
          rewrite [prepared.facePosition_read face] at read
          have actualEdge : (prepared.complex.faceBoundary face).edgeAt edge.base = edge :=
            prepared.faceBoundary_edgeAt face edge.base
          rewrite [actualEdge] at read
          rewrite [read]
          exact .inr (.inr rfl)
      | inr face =>
          refine ⟨prepared.triangleIndex (prepared.facePosition face) 0 0, ?_⟩
          have read := triangles.first_read (prepared.facePosition face) 0
          dsimp only at read
          rewrite [prepared.facePosition_read face] at read
          rewrite [read]
          rcases face with ⟨hemisphere, sheet⟩
          cases hemisphere <;> exact .inl rfl

end TrianglePairs.Triangles

/-- Subdivision preserves the original corrected genus in the actual triangle and vertex counts.

The old vertices, lifted-edge midpoints and hemisphere centers are the
same three retained blocks. The equation is obtained from their original
cellular Euler balance and the actual four-triangles-per-edge count.
-/
theorem triangle_euler_balance (prepared : curve.CellPreparation) :
    2 * prepared.triangleVertexCount + 4 * curve.genusCertificate.genus = prepared.triangleCount + 4 := by
  have original := prepared.euler_balance
  rewrite [prepared.complex_eq, prepared.components.cellComplex_vertexCount prepared.positions prepared.lowers,
    prepared.components.cellComplex_faceCount prepared.positions prepared.lowers,
    prepared.components.cellComplex_edgeCount prepared.positions prepared.lowers,
    ← prepared.components.components_length] at original
  have count : prepared.triangleCount = 4 * ((curve.polynomial.natDegree + 1) * sheets) :=
    (show prepared.triangleCount =
      2 * (curve.polynomial.natDegree + 1) * prepared.complex.faces.length by
        unfold triangleCount
        ring1).trans prepared.triangle_count
  change 2 * ((curve.polynomial.natDegree + prepared.components.components.length) +
    (sheets * (curve.polynomial.natDegree + 1) + sheets * 2)) + 4 * curve.genusCertificate.genus = _
  rewrite [Nat.mul_comm sheets (curve.polynomial.natDegree + 1), Nat.mul_comm sheets 2, count]
  omega0

namespace Linear

open Purelib.Data.Fin.Cyclic
open Purelib.Data.List
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)

/-- Read the actual component selected by the original cached position of the original zero sheet. -/
def componentIndex (prepared : curve.CellPreparation) : Fin prepared.components.components.length :=
  (prepared.positions.get ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo⟩).1

/-- Original bounded positions in that same retained orbit, without constructing another orbit. -/
@[expose] def Position (prepared : curve.CellPreparation) : Type :=
  Fin (prepared.components.component (componentIndex prepared)).2.labels.length

/-- Read the original retained sheet at an actual position of the selected component. -/
def label (prepared : curve.CellPreparation) (position : Position prepared) : Fin sheets :=
  (prepared.components.component (componentIndex prepared)).2.get position

/-- The next original position in that same stored component. -/
def next (prepared : curve.CellPreparation) (position : Position prepared) : Position prepared :=
  Successor.cyclicSuccessor (prepared.components.component (componentIndex prepared)).2.labels_positive position

/-- The next retained position is the cyclic successor for its original positive orbit length. -/
theorem next_eq (prepared : curve.CellPreparation) (position : Position prepared) :
    next prepared position =
      Successor.cyclicSuccessor
        (prepared.components.component (componentIndex prepared)).2.labels_positive position := by
  rfl

/-- The previous original position in that same stored component. -/
private def previous (prepared : curve.CellPreparation) (position : Position prepared) : Position prepared :=
  Predecessor.cyclicPredecessor (prepared.components.component (componentIndex prepared)).2.labels_positive position

/-- Reading the original successor after its predecessor retains the same position. -/
private theorem next_previous (prepared : curve.CellPreparation) (position : Position prepared) :
    next prepared (previous prepared position) = position := Successor.successor_predecessor _ _

/-- Reading the original predecessor after its successor retains the same position. -/
private theorem previous_next (prepared : curve.CellPreparation) (position : Position prepared) :
    previous prepared (next prepared position) = position := Successor.predecessor_successor _ _

/-- The actual saved action advances that same original orbit label. -/
theorem label_next (prepared : curve.CellPreparation) (position : Position prepared) :
    prepared.components.action.forward (label prepared position) = label prepared (next prepared position) :=
  prepared.components.component_successor _ position

/-- Degree one identifies the original component occurrence of every cached label. -/
private theorem component_read (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    (sheet : Fin sheets) : (prepared.positions.get sheet).1 = componentIndex prepared :=
  prepared.components.component_eq_of_ramification_one (curve.ramificationDivisor_eq_one_of_degree_one one) _ _

/-- Transport an original cached local position only along equality of its same retained component index. -/
def position (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1) (sheet : Fin sheets) :
    Position prepared :=
  let cached := prepared.positions.get sheet
  Fin.cast (congrArg (fun component => (prepared.components.component component).2.labels.length)
    (component_read prepared one sheet)) cached.2

/-- A scalar component-index transport preserves the complete original label reading. -/
private theorem label_cast (prepared : curve.CellPreparation)
    (component : Fin prepared.components.components.length)
    (index : Fin (prepared.components.component component).2.labels.length)
    (same : component = componentIndex prepared) :
    label prepared (Fin.cast
      (congrArg (fun entry => (prepared.components.component entry).2.labels.length) same) index) =
      prepared.components.decomposition.read ⟨component, index⟩ := by
  cases same
  rfl

/-- The actual cached lookup reads back the same supplied original sheet label. -/
theorem label_position (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    (sheet : Fin sheets) : label prepared (position prepared one sheet) = sheet :=
  (label_cast prepared (prepared.positions.get sheet).1 (prepared.positions.get sheet).2
    (component_read prepared one sheet)).trans (prepared.positions.read_get sheet)

/-- The original duplicate-free orbit word keeps its bounded positions distinct. -/
theorem label_injective (prepared : curve.CellPreparation) : Function.Injective (label prepared) := by
  intro first last same
  exact Fin.ext (Nodup.getElem_index_injective
    (prepared.components.component (componentIndex prepared)).2.labels_nodup first.isLt last.isLt same)

/-- The original label lookup recovers the same retained local orbit position. -/
theorem position_label (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    (index : Position prepared) : position prepared one (label prepared index) = index :=
  label_injective prepared (label_position prepared one _)

/-- The retained orbit has exactly the original sheet count in degree one. -/
theorem position_count (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1) :
    (prepared.components.component (componentIndex prepared)).2.labels.length = sheets :=
  (prepared.components.component_length _).trans (curve.infinityBasePower_eq_of_degree_one one)

/-- The original zero polygon edge index. -/
private def zeroBase (curve : Curve sheets) : Fin (curve.polynomial.natDegree + 1) := ⟨0, Nat.zero_lt_succ _⟩

/-- The original first positive polygon edge index. -/
private def oneBase (curve : Curve sheets) : Fin (curve.polynomial.natDegree + 1) :=
  ⟨1, Nat.succ_lt_succ curve.degreePositive⟩

/-- The selected finite branch vertex in the original subdivision's first block. -/
def finitePole (prepared : curve.CellPreparation) : Fin prepared.triangleVertexCount :=
  prepared.nodeLabel (.inl (.inl ⟨0, curve.degreePositive⟩))

/-- The actual selected infinity component in the same original subdivision block. -/
def infinityPole (prepared : curve.CellPreparation) : Fin prepared.triangleVertexCount :=
  prepared.nodeLabel (.inl (.inr (componentIndex prepared)))

/-- Four consecutive original midpoint and center owners per retained orbit position.

The lower center uses the NEXT actual action label. This is the same face
whose base-one edge is the current upper face's original base-one edge.
No sheet ordering is inferred from counts or from geometric phase labels.
-/
def equatorOwner (prepared : curve.CellPreparation) (index : Position prepared) (slot : Fin 4) :
    Sum (Attachment.Edge sheets (curve.polynomial.natDegree + 1)) (Attachment.Face sheets) :=
  let current := label prepared index
  let following := label prepared (next prepared index)
  if slot.val = 0 then .inl ⟨(zeroBase curve), current⟩
  else if slot.val = 1 then .inr ⟨.upper, current⟩
  else if slot.val = 2 then .inl ⟨(oneBase curve), current⟩
  else .inr ⟨.lower, following⟩

/-- Read that same original midpoint or center through the retained finite-block label map. -/
def equatorVertex (prepared : curve.CellPreparation) (index : Position prepared) (slot : Fin 4) :
    Fin prepared.triangleVertexCount := prepared.nodeLabel (.inr (equatorOwner prepared index slot))

/-- The original next equator owner, including the final-to-first stored orbit transition. -/
def equatorNext (prepared : curve.CellPreparation) (index : Position prepared) (slot : Fin 4) :
    Position prepared × Fin 4 :=
  if slot.val = 0 then (index, 1)
  else if slot.val = 1 then (index, 2)
  else if slot.val = 2 then (index, 3)
  else (next prepared index, 0)

/-- The same original successor retains its complete current-or-next position and slot branch. -/
theorem equatorNext_eq (prepared : curve.CellPreparation) (index : Position prepared) (slot : Fin 4) :
    equatorNext prepared index slot =
      if slot.val = 0 then (index, 1)
      else if slot.val = 1 then (index, 2)
      else if slot.val = 2 then (index, 3)
      else (next prepared index, 0) := by rfl

/-- The original equator successor retains its displayed four-slot cyclic transition. -/
theorem equatorNext_slot (prepared : curve.CellPreparation) (index : Position prepared) (slot : Fin 4) :
    (equatorNext prepared index slot).2 =
      if slot.val = 0 then 1 else if slot.val = 1 then 2 else if slot.val = 2 then 3 else 0 := by
  unfold equatorNext
  by_cases zero : slot.val = 0
  · simp only [-eq_self, -iff_self, ite_eq_left zero]
    rfl
  · simp only [-eq_self, -iff_self, ite_eq_right zero]
    by_cases first : slot.val = 1
    · simp only [-eq_self, -iff_self, ite_eq_left first]
      rfl
    · simp only [-eq_self, -iff_self, ite_eq_right first]
      by_cases second : slot.val = 2
      · simp only [-eq_self, -iff_self, ite_eq_left second]
        rfl
      · simp only [-eq_self, -iff_self, ite_eq_right second]
        rfl

/-- Read the original predecessor in the full retained orbit-and-slot equator cycle.

The ordinary finite predecessor acts on the original row-major product
index. Decoding that same value retains its bounded orbit position and
slot, together with the exact original equator successor equation.
-/
def equatorPrevious (prepared : curve.CellPreparation) (index : Position prepared) (slot : Fin 4) :
    {before : Position prepared × Fin 4 // equatorNext prepared before.1 before.2 = (index, slot)} := by
  let positive := (prepared.components.component (componentIndex prepared)).2.labels_positive
  let productPositive := Nat.mul_pos positive (by decide : 0 < 4)
  let current := _root_.Fin.mkDivMod index slot
  let backward := Predecessor.cyclicPredecessor productPositive current
  let before : Position prepared × Fin 4 := (divNat backward, modNat backward)
  have split := Code.split_cyclicSuccessor_four positive backward
  have actual := equatorNext_eq prepared before.1 before.2
  rewrite [next_eq] at actual
  have returned :
      (divNat (Successor.cyclicSuccessor productPositive backward),
        modNat (Successor.cyclicSuccessor productPositive backward)) = (index, slot) :=
    (congrArg (fun value => (divNat value, modNat value))
      (Successor.successor_predecessor productPositive current)).trans
        (Prod.ext (divNat_mkDivMod index slot) (modNat_mkDivMod index slot))
  exact ⟨before, actual.trans (split.symm.trans returned)⟩

/-- Recover an original midpoint or center owner using only the already cached sheet positions. -/
def locateEquator (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1) :
    Sum (Attachment.Edge sheets (curve.polynomial.natDegree + 1)) (Attachment.Face sheets) →
      Position prepared × Fin 4
  | .inl edge => (position prepared one edge.sheet, if edge.base.val = 0 then 0 else 2)
  | .inr ⟨.upper, sheet⟩ => (position prepared one sheet, 1)
  | .inr ⟨.lower, sheet⟩ => (previous prepared (position prepared one sheet), 3)

/-- The original base-zero lower matching keeps its actual sheet unchanged. -/
private theorem lower_zero (prepared : curve.CellPreparation) (sheet : Fin sheets) :
    (prepared.lowers.get (zeroBase curve)).forward sheet = sheet :=
  congrArg (fun matching : Bijection sheets sheets => matching.forward sheet) (prepared.lowers.get_eq _)

/-- At degree one the original action is the actual inverse of the same saved phase permutation. -/
private theorem action_read (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    (sheet : Fin sheets) : prepared.components.action.forward sheet =
      prepared.components.loop.phase.permutation.backward sheet :=
  (congrArg (fun matching : Bijection sheets sheets => matching.forward sheet)
    prepared.components.action_eq).trans
      (congrArg (fun exponent => (Bijection.power prepared.components.loop.phase.permutation.reverse exponent).forward
        sheet) one)

/-- The actual next lower face shares the same complete base-one edge sheet. -/
private theorem lower_one (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    (index : Position prepared) :
    (prepared.lowers.get (oneBase curve)).forward (label prepared (next prepared index)) = label prepared index :=
  (congrArg (prepared.lowers.get (oneBase curve)).forward (label_next prepared index).symm).trans
    ((congrArg (fun matching : Bijection sheets sheets =>
      matching.forward (prepared.components.action.forward (label prepared index)))
        (prepared.lowers.get_eq _)).trans
      ((congrArg prepared.components.loop.phase.permutation.forward
        (action_read prepared one _)).trans
          (prepared.components.loop.phase.permutation.forward_backward _)))

/-- The zero-base start is the same actual infinity component, with no numerical vertex identification. -/
private theorem start_zero (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    (sheet : Fin sheets) : vertexLabel (prepared.components.edgeStart prepared.positions ⟨(zeroBase curve), sheet⟩) =
      infinityPole prepared :=
  congrArg (fun component => prepared.nodeLabel (.inl (.inr component))) (component_read prepared one sheet)

/-- The zero-base finish is the original unique finite branch vertex. -/
private theorem finish_zero (prepared : curve.CellPreparation) (sheet : Fin sheets) :
    vertexLabel (prepared.components.edgeFinish prepared.positions ⟨zeroBase curve, sheet⟩) =
      finitePole prepared := by
  have successor : Successor.cyclicSuccessor (Nat.zero_lt_succ curve.polynomial.natDegree)
      (zeroBase curve) = oneBase curve :=
    Successor.cyclicSuccessor_of_lt _ _ (Nat.succ_lt_succ curve.degreePositive)
  exact congrArg (fun base => vertexLabel (prepared.components.vertexAbove prepared.positions base sheet)) successor

/-- The base-one start is the same original finite branch vertex. -/
private theorem start_one (prepared : curve.CellPreparation) (sheet : Fin sheets) :
    vertexLabel (prepared.components.edgeStart prepared.positions ⟨(oneBase curve), sheet⟩) = finitePole prepared := rfl

/-- Degree one closes the base-one edge at the same actual infinity component. -/
private theorem finish_one (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    (sheet : Fin sheets) : vertexLabel (prepared.components.edgeFinish prepared.positions ⟨(oneBase curve), sheet⟩) =
      infinityPole prepared := by
  have terminal : ((oneBase curve) : Fin (curve.polynomial.natDegree + 1)) = Fin.last curve.polynomial.natDegree :=
    Fin.ext one.symm
  have successor := (congrArg (Successor.cyclicSuccessor (Nat.zero_lt_succ curve.polynomial.natDegree))
    terminal).trans (Successor.cyclicSuccessor_last _)
  exact (congrArg (fun base => vertexLabel (prepared.components.vertexAbove prepared.positions base sheet))
    successor).trans (start_zero prepared one sheet)

/-- The same original flat triangle source selected by its actual face, base and half. -/
def sourceAt (prepared : curve.CellPreparation) (face : Attachment.Face sheets)
    (base : Fin (curve.polynomial.natDegree + 1)) (half : Fin 2) : Fin prepared.triangleCount :=
  prepared.triangleIndex (prepared.facePosition face) base half

/-- Locate each original sector half by its consecutive equator edge and original pole.

True selects the actual infinity-side triangle; false selects the finite
side. The returned value is an ORIGINAL flat source index, not a new
triangle owner or a replacement enumeration.
-/
def triangleSource (prepared : curve.CellPreparation) (index : Position prepared) (slot : Fin 4)
    (north : Bool) : Fin prepared.triangleCount :=
  let current := label prepared index
  let following := label prepared (next prepared index)
  if slot.val = 0 then sourceAt prepared ⟨.upper, current⟩ (zeroBase curve) (if north then 0 else 1)
  else if slot.val = 1 then sourceAt prepared ⟨.upper, current⟩ (oneBase curve) (if north then 1 else 0)
  else if slot.val = 2 then sourceAt prepared ⟨.lower, following⟩ (oneBase curve) (if north then 1 else 0)
  else sourceAt prepared ⟨.lower, following⟩ (zeroBase curve) (if north then 0 else 1)

/-- The exact positive corner rotation for each original hemisphere/sector half. -/
private def rotateOnce (slot : Fin 4) (north : Bool) : Bool :=
  if slot.val = 0 then north else if slot.val = 2 then north else !north

/-- Read the same three original triangle vertices in their specified positive cyclic rotation. -/
private def rotatedVertices {vertexCount : Nat} (triangle : OrientedTriangle vertexCount) (once : Bool) :
    Fin vertexCount × Fin vertexCount × Fin vertexCount :=
  if once then (triangle.second, triangle.third, triangle.first)
  else (triangle.third, triangle.first, triangle.second)

/-- Read the retained source triangle through the original saved triangle bank. -/
private theorem sourceAt_read (prepared : curve.CellPreparation) {pairs : prepared.TrianglePairs}
    (triangles : pairs.Triangles) (face : Attachment.Face sheets)
    (base : Fin (curve.polynomial.natDegree + 1)) (half : Fin 2) :
    (triangles.get (sourceAt prepared face base half)).val =
      if half.val = 0 then (prepared.trianglePair face base).1 else (prepared.trianglePair face base).2 :=
  (triangles.get_triangleIndex _ base half).trans
    (congrArg (fun actual => if half.val = 0 then (prepared.trianglePair actual base).1
      else (prepared.trianglePair actual base).2) (prepared.facePosition_read face))

/-- The upper sector retains its original center, original edge and both actual endpoint owners. -/
private theorem upper_pair (prepared : curve.CellPreparation) (sheet : Fin sheets)
    (base : Fin (curve.polynomial.natDegree + 1)) :
    prepared.trianglePair ⟨.upper, sheet⟩ base =
      (⟨centerLabel ⟨.upper, sheet⟩,
        vertexLabel (prepared.components.edgeStart prepared.positions ⟨base, sheet⟩),
        midpointLabel ⟨base, sheet⟩⟩,
       ⟨centerLabel ⟨.upper, sheet⟩, midpointLabel ⟨base, sheet⟩,
        vertexLabel (prepared.components.edgeFinish prepared.positions ⟨base, sheet⟩)⟩) := by
  change orientedPair (prepared.complex.faceBoundary ⟨.upper, sheet⟩) _ _ _ .upper base = _
  unfold orientedPair Attachment.CyclicAttachment.trianglePair
  rewrite [prepared.faceBoundary_edgeAt ⟨.upper, sheet⟩ base]
  rfl

/-- The lower sector reverses those same two original triangles and reads its same cached edge matching. -/
private theorem lower_pair (prepared : curve.CellPreparation) (sheet : Fin sheets)
    (base : Fin (curve.polynomial.natDegree + 1)) :
    let edge : Attachment.Edge sheets (curve.polynomial.natDegree + 1) :=
      ⟨base, (prepared.lowers.get base).forward sheet⟩
    prepared.trianglePair ⟨.lower, sheet⟩ base =
      (⟨centerLabel ⟨.lower, sheet⟩, midpointLabel edge,
        vertexLabel (prepared.components.edgeStart prepared.positions edge)⟩,
       ⟨centerLabel ⟨.lower, sheet⟩,
        vertexLabel (prepared.components.edgeFinish prepared.positions edge), midpointLabel edge⟩) := by
  change orientedPair (prepared.complex.faceBoundary ⟨.lower, sheet⟩) _ _ _ .lower base = _
  unfold orientedPair Attachment.CyclicAttachment.trianglePair
  rewrite [prepared.faceBoundary_edgeAt ⟨.lower, sheet⟩ base]
  rfl

/-- Four bounded slot values exhaust the original midpoint/center order. -/
private theorem slot_cases (slot : Fin 4) : slot = 0 ∨ slot = 1 ∨ slot = 2 ∨ slot = 3 := by
  by_cases zero : slot.val = 0
  · exact .inl (Fin.ext zero)
  · by_cases first : slot.val = 1
    · exact .inr (.inl (Fin.ext first))
    · by_cases second : slot.val = 2
      · exact .inr (.inr (.inl (Fin.ext second)))
      · exact .inr (.inr (.inr (Fin.ext (by have bound := slot.isLt; omega0))))

/-- The original owner lookup recovers each retained orbit position and its actual midpoint/center slot. -/
theorem locateEquator_owner (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    (index : Position prepared) (slot : Fin 4) :
    locateEquator prepared one (equatorOwner prepared index slot) = (index, slot) := by
  rcases slot_cases slot with zero | first | second | last
  · subst slot
    exact congrArg (fun position => (position, (0 : Fin 4))) (position_label prepared one index)
  · subst slot
    exact congrArg (fun position => (position, (1 : Fin 4))) (position_label prepared one index)
  · subst slot
    exact congrArg (fun position => (position, (2 : Fin 4))) (position_label prepared one index)
  · subst slot
    exact congrArg (fun position => (position, (3 : Fin 4)))
      ((congrArg (previous prepared) (position_label prepared one (next prepared index))).trans
        (previous_next prepared index))

/-- Every original midpoint or center is recovered as that same owner, not merely an equal vertex count. -/
theorem owner_locateEquator (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    (owner : Sum (Attachment.Edge sheets (curve.polynomial.natDegree + 1)) (Attachment.Face sheets)) :
    equatorOwner prepared (locateEquator prepared one owner).1 (locateEquator prepared one owner).2 = owner := by
  cases owner with
  | inl edge =>
      by_cases zero : edge.base.val = 0
      · have base : edge.base = zeroBase curve := Fin.ext zero
        dsimp only [locateEquator]
        rewrite [ite_eq_left zero]
        change Sum.inl (Attachment.Edge.mk (zeroBase curve)
          (label prepared (position prepared one edge.sheet))) = Sum.inl edge
        exact congrArg Sum.inl (congrArg₂ Attachment.Edge.mk base.symm (label_position prepared one edge.sheet))
      · have base : edge.base = oneBase curve := by
          apply Fin.ext
          have bound : edge.base.val < 2 :=
            Eq.mp (congrArg (fun count : Nat => edge.base.val < count + 1) one) edge.base.isLt
          change edge.base.val = 1
          omega0
        dsimp only [locateEquator]
        rewrite [ite_eq_right zero]
        change Sum.inl (Attachment.Edge.mk (oneBase curve)
          (label prepared (position prepared one edge.sheet))) = Sum.inl edge
        exact congrArg Sum.inl (congrArg₂ Attachment.Edge.mk base.symm (label_position prepared one edge.sheet))
  | inr face =>
      cases face with
      | mk hemisphere sheet =>
          cases hemisphere with
          | upper =>
              exact congrArg (fun value => Sum.inr (Attachment.Face.mk .upper value))
                (label_position prepared one sheet)
          | lower =>
              exact congrArg (fun value => Sum.inr (Attachment.Face.mk .lower value))
                ((congrArg (label prepared) (next_previous prepared (position prepared one sheet))).trans
                  (label_position prepared one sheet))

/-- The actual midpoint/center vertex map preserves both the retained position and original slot. -/
theorem equatorVertex_injective (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    (first last : Position prepared) (firstSlot lastSlot : Fin 4)
    (same : equatorVertex prepared first firstSlot = equatorVertex prepared last lastSlot) :
    (first, firstSlot) = (last, lastSlot) := by
  have nodes := prepared.nodeLabel_injective same
  have owners := Sum.inr.inj nodes
  exact (locateEquator_owner prepared one first firstSlot).symm.trans
    ((congrArg (locateEquator prepared one) owners).trans (locateEquator_owner prepared one last lastSlot))

set_option genInjectivity false in
/-- An actual pole or an original equator vertex in a degree-one sector. -/
inductive BoundaryVertex (prepared : curve.CellPreparation) where
  /-- The original finite branch pole. -/
  | finite
  /-- An original equator position and its bounded slot. -/
  | equator (index : Position prepared) (slot : Fin 4)
  /-- The original degree-one infinity component pole. -/
  | infinity

namespace BoundaryVertex

/-- Read this vertex in the original triangle label bank. -/
@[expose] def label {prepared : curve.CellPreparation} :
    BoundaryVertex prepared → Fin prepared.triangleVertexCount
  | .finite => finitePole prepared
  | .equator index slot => equatorVertex prepared index slot
  | .infinity => infinityPole prepared

/-- Read the original finite-block owner of an actual boundary vertex. -/
private def owner {prepared : curve.CellPreparation} : BoundaryVertex prepared → prepared.LabelNode
  | .finite => .inl (.inl ⟨0, curve.degreePositive⟩)
  | .equator index slot => .inr (equatorOwner prepared index slot)
  | .infinity => .inl (.inr (componentIndex prepared))

/-- Boundary labels use their original finite-block owner map. -/
private theorem label_owner {prepared : curve.CellPreparation} (vertex : BoundaryVertex prepared) :
    vertex.label = prepared.nodeLabel vertex.owner := by
  cases vertex <;> rfl

/-- Boundary labels identify the actual pole or the exact equator position and slot. -/
theorem label_injective (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    {left right : BoundaryVertex prepared} (same : left.label = right.label) : left = right := by
  have owners := prepared.nodeLabel_injective
    ((label_owner left).symm.trans (same.trans (label_owner right)))
  cases left with
  | finite =>
      cases right with
      | finite => rfl
      | equator _ _ => nomatch owners
      | infinity => nomatch (Sum.inl.inj owners)
  | infinity =>
      cases right with
      | finite => nomatch (Sum.inl.inj owners)
      | equator _ _ => nomatch owners
      | infinity => rfl
  | equator left leftSlot =>
      cases right with
      | finite => nomatch owners
      | infinity => nomatch owners
      | equator right rightSlot =>
          exact congrArg (fun location : Position prepared × Fin 4 =>
            BoundaryVertex.equator location.1 location.2)
              (equatorVertex_injective prepared one left right leftSlot rightSlot same)

end BoundaryVertex

/-- Locate every original face/base/half in its same retained ring and pole coordinates. -/
def locateTriangle (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    (face : Attachment.Face sheets) (base : Fin (curve.polynomial.natDegree + 1)) (half : Fin 2) :
    (Position prepared × Fin 4) × Bool :=
  let cached := position prepared one face.lift
  let index := match face.hemisphere with | .upper => cached | .lower => previous prepared cached
  let slot : Fin 4 := if base.val = 0 then
    (match face.hemisphere with | .upper => 0 | .lower => 3)
    else (match face.hemisphere with | .upper => 1 | .lower => 2)
  let north := if base.val = 0 then decide (half.val = 0) else decide (half.val = 1)
  ((index, slot), north)

/-- The explicit ring lookup selects exactly the same original structured triangle source. -/
theorem triangleSource_locateTriangle (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    (face : Attachment.Face sheets) (base : Fin (curve.polynomial.natDegree + 1)) (half : Fin 2) :
    let selected := locateTriangle prepared one face base half
    triangleSource prepared selected.1.1 selected.1.2 selected.2 = sourceAt prepared face base half := by
  have baseCases : base = zeroBase curve ∨ base = oneBase curve := by
    by_cases zero : base.val = 0
    · exact .inl (Fin.ext zero)
    · exact .inr (Fin.ext (by
        have bound : base.val < 2 :=
          Eq.mp (congrArg (fun count : Nat => base.val < count + 1) one) base.isLt
        change base.val = 1
        omega0))
  rcases face with ⟨hemisphere, sheet⟩
  rcases baseCases with zero | first <;> subst base
  all_goals rcases half_cases half with zero | first <;> subst half
  all_goals cases hemisphere
  all_goals
    simp only [-eq_self, -iff_self, locateTriangle, triangleSource, zeroBase, oneBase,
      label_position prepared one sheet, next_previous prepared (position prepared one sheet),
      (show (0 : Fin 2).val = 0 from rfl),
      (show (1 : Fin 2).val = 1 from rfl),
      ite_eq_left (show (0 : Nat) = 0 from rfl),
      ite_eq_right (by decide : (1 : Nat) ≠ 0),
      ite_eq_left (show (true : Bool) = true from rfl),
      ite_eq_right (by decide : (false : Bool) ≠ true),
      (show decide ((0 : Nat) = 0) = true from rfl),
      (show decide ((0 : Nat) = 1) = false from rfl),
      (show decide ((1 : Nat) = 0) = false from rfl),
      (show decide ((1 : Nat) = 1) = true from rfl)]
  all_goals rfl

/-- Locate an actual original flat source by its same retained face/base/half decoding. -/
def locateSource (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    (source : Fin prepared.triangleCount) : (Position prepared × Fin 4) × Bool :=
  let face : Fin prepared.complex.faces.length := divNat source
  let base : Fin (curve.polynomial.natDegree + 1) := divNat (modNat source)
  let half : Fin 2 := modNat (modNat source)
  locateTriangle prepared one (prepared.complex.faces[face.val]'face.isLt) base half

/-- Every original flat triangle source is retained by the explicit ring correspondence. -/
theorem triangleSource_locateSource (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    (source : Fin prepared.triangleCount) :
    let selected := locateSource prepared one source
    triangleSource prepared selected.1.1 selected.1.2 selected.2 = source := by
  let face : Fin prepared.complex.faces.length := divNat source
  let base : Fin (curve.polynomial.natDegree + 1) := divNat (modNat source)
  let half : Fin 2 := modNat (modNat source)
  have original := triangleSource_locateTriangle prepared one
    (prepared.complex.faces[face.val]'face.isLt) base half
  have faceRead := prepared.facePosition_get face
  have tailRead := mkDivMod_divNat_modNat (modNat source)
  have sourceRead := mkDivMod_divNat_modNat source
  exact original.trans ((congrArg (fun first => first.mkDivMod (base.mkDivMod half)) faceRead).trans
    ((congrArg (fun tail => face.mkDivMod tail) tailRead).trans sourceRead))

/-- Decoding the original face/base/half index reads that same retained face and those same bounded coordinates. -/
private theorem locateSource_sourceAt (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    (face : Attachment.Face sheets) (base : Fin (curve.polynomial.natDegree + 1)) (half : Fin 2) :
    locateSource prepared one (sourceAt prepared face base half) =
      locateTriangle prepared one face base half := by
  simp only [-eq_self, -iff_self, locateSource, sourceAt, triangleIndex, divNat_mkDivMod,
    modNat_mkDivMod, prepared.facePosition_read face]
  rfl

/-- The original source index retains the complete ring position, midpoint/center slot and pole selection. -/
theorem locateSource_triangleSource (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    (index : Position prepared) (slot : Fin 4) (north : Bool) :
    locateSource prepared one (triangleSource prepared index slot north) = ((index, slot), north) := by
  rcases slot_cases slot with zero | first | second | last
  all_goals subst slot; cases north
  all_goals
    simp only [-eq_self, -iff_self, triangleSource, locateSource_sourceAt, locateTriangle,
      position_label prepared one, previous_next prepared index, zeroBase, oneBase,
      (show (0 : Fin 4).val = 0 from rfl),
      (show (1 : Fin 4).val = 1 from rfl),
      (show (2 : Fin 4).val = 2 from rfl),
      (show (3 : Fin 4).val = 3 from rfl),
      (show (0 : Fin 2).val = 0 from rfl),
      (show (1 : Fin 2).val = 1 from rfl),
      ite_eq_left (show (0 : Nat) = 0 from rfl),
      ite_eq_left (show (1 : Nat) = 1 from rfl),
      ite_eq_left (show (2 : Nat) = 2 from rfl),
      ite_eq_right (by decide : (0 : Nat) ≠ 1),
      ite_eq_right (by decide : (0 : Nat) ≠ 2),
      ite_eq_right (by decide : (1 : Nat) ≠ 0),
      ite_eq_right (by decide : (1 : Nat) ≠ 2),
      ite_eq_right (by decide : (2 : Nat) ≠ 0),
      ite_eq_right (by decide : (2 : Nat) ≠ 1),
      ite_eq_right (by decide : (3 : Nat) ≠ 0),
      ite_eq_right (by decide : (3 : Nat) ≠ 1),
      ite_eq_right (by decide : (3 : Nat) ≠ 2),
      ite_eq_left (show (true : Bool) = true from rfl),
      ite_eq_right (by decide : (false : Bool) ≠ true),
      (show decide ((0 : Nat) = 0) = true from rfl),
      (show decide ((0 : Nat) = 1) = false from rfl),
      (show decide ((1 : Nat) = 0) = false from rfl),
      (show decide ((1 : Nat) = 1) = true from rfl)]
  all_goals rfl

/-- Every original triangle is the same pole and consecutive equator vertices in an explicit corner rotation.

The proof consumes the actual saved triangle readback and the original
complete lower-edge equality. It does not substitute an independently
prepared triangle or infer an orientation from a count.
-/
private theorem triangle_vertices (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    {pairs : prepared.TrianglePairs} (triangles : pairs.Triangles)
    (index : Position prepared) (slot : Fin 4) (north : Bool) :
    rotatedVertices (triangles.get (triangleSource prepared index slot north)).val (rotateOnce slot north) =
      let following := equatorNext prepared index slot
      if north then (infinityPole prepared, equatorVertex prepared index slot,
        equatorVertex prepared following.1 following.2)
      else (finitePole prepared, equatorVertex prepared following.1 following.2,
        equatorVertex prepared index slot) := by
  rcases slot_cases slot with zero | first | second | last
  case' inl =>
    subst slot
    have sourceRead : triangleSource prepared index 0 north =
        sourceAt prepared ⟨.upper, label prepared index⟩ (zeroBase curve) (if north then 0 else 1) := by
      rfl
    rewrite [sourceRead, sourceAt_read]
  case' inr.inl =>
    subst slot
    have sourceRead : triangleSource prepared index 1 north =
        sourceAt prepared ⟨.upper, label prepared index⟩ (oneBase curve) (if north then 1 else 0) := by
      rfl
    rewrite [sourceRead, sourceAt_read]
  case' inr.inr.inl =>
    subst slot
    have sourceRead : triangleSource prepared index 2 north =
        sourceAt prepared ⟨.lower, label prepared (next prepared index)⟩ (oneBase curve)
          (if north then 1 else 0) := by
      rfl
    rewrite [sourceRead, sourceAt_read]
  case' inr.inr.inr =>
    subst slot
    have sourceRead : triangleSource prepared index 3 north =
        sourceAt prepared ⟨.lower, label prepared (next prepared index)⟩ (zeroBase curve)
          (if north then 0 else 1) := by
      rfl
    rewrite [sourceRead, sourceAt_read]
  all_goals cases north
  all_goals
    simp only [-eq_self, -iff_self, upper_pair, lower_pair,
      rotateOnce, rotatedVertices, equatorNext, equatorVertex, equatorOwner, nodeLabel,
      lower_zero, lower_one prepared one index, start_zero prepared one, finish_zero,
      start_one, finish_one prepared one,
      (show (0 : Fin 4).val = 0 from rfl),
      (show (1 : Fin 4).val = 1 from rfl),
      (show (2 : Fin 4).val = 2 from rfl),
      (show (3 : Fin 4).val = 3 from rfl),
      (show (0 : Fin 2).val = 0 from rfl),
      (show (1 : Fin 2).val = 1 from rfl),
      ite_eq_left (show (0 : Nat) = 0 from rfl),
      ite_eq_left (show (1 : Nat) = 1 from rfl),
      ite_eq_left (show (2 : Nat) = 2 from rfl),
      ite_eq_right (by decide : (0 : Nat) ≠ 1),
      ite_eq_right (by decide : (0 : Nat) ≠ 2),
      ite_eq_right (by decide : (1 : Nat) ≠ 0),
      ite_eq_right (by decide : (1 : Nat) ≠ 2),
      ite_eq_right (by decide : (2 : Nat) ≠ 0),
      ite_eq_right (by decide : (2 : Nat) ≠ 1),
      ite_eq_right (by decide : (3 : Nat) ≠ 0),
      ite_eq_right (by decide : (3 : Nat) ≠ 1),
      ite_eq_right (by decide : (3 : Nat) ≠ 2),
      ite_eq_left (show (true : Bool) = true from rfl),
      ite_eq_right (by decide : (false : Bool) ≠ true),
      (show (!true) = false from rfl),
      (show (!false) = true from rfl)]
  all_goals rfl

/-- The three ORIGINAL source increments in the same positive cyclic corner order. -/
def sourceWord (prepared : curve.CellPreparation) (index : Position prepared) (slot : Fin 4)
    (north : Bool) : List (SourceEdge prepared.triangleCount) :=
  let source := triangleSource prepared index slot north
  if rotateOnce slot north then [⟨source, 1, 2⟩, ⟨source, 2, 0⟩, ⟨source, 0, 1⟩]
  else [⟨source, 2, 0⟩, ⟨source, 0, 1⟩, ⟨source, 1, 2⟩]

/-- The original source word projects to that same retained pole-sector boundary. -/
theorem sourceWord_project (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    {pairs : prepared.TrianglePairs} (triangles : pairs.Triangles)
    (index : Position prepared) (slot : Fin 4) (north : Bool) :
    (sourceWord prepared index slot north).map (fun source => source.project (fun i => (triangles.get i).val)) =
      let following := equatorNext prepared index slot
      let pole := if north then infinityPole prepared else finitePole prepared
      let first := if north then equatorVertex prepared index slot
        else equatorVertex prepared following.1 following.2
      let last := if north then equatorVertex prepared following.1 following.2
        else equatorVertex prepared index slot
      [⟨pole, first⟩, ⟨first, last⟩, ⟨last, pole⟩] := by
  let triangle := (triangles.get (triangleSource prepared index slot north)).val
  let edges : Fin prepared.triangleVertexCount × Fin prepared.triangleVertexCount ×
      Fin prepared.triangleVertexCount → List (OrientedEdge prepared.triangleVertexCount) :=
    fun triple => [⟨triple.1, triple.2.1⟩, ⟨triple.2.1, triple.2.2⟩, ⟨triple.2.2, triple.1⟩]
  have projected : (sourceWord prepared index slot north).map
      (fun source => source.project (fun i => (triangles.get i).val)) =
        edges (rotatedVertices triangle (rotateOnce slot north)) := by
    unfold sourceWord rotatedVertices
    cases rotateOnce slot north <;> rfl
  have word := congrArg edges (triangle_vertices prepared one triangles index slot north)
  cases north <;> exact projected.trans word

/-- The original finite-pole-to-base-one-midpoint source in the upper hemisphere. -/
def finiteSource (prepared : curve.CellPreparation) (index : Position prepared) :
    SourceEdge prepared.triangleCount :=
  ⟨triangleSource prepared index 1 false, 1, 2⟩

/-- The same original source projects from the finite branch pole to its original labelled midpoint. -/
theorem finiteSource_project (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    {pairs : prepared.TrianglePairs} (triangles : pairs.Triangles) (index : Position prepared) :
    (finiteSource prepared index).project (fun source => (triangles.get source).val) =
      ⟨finitePole prepared, equatorVertex prepared index 2⟩ := by
  have original := sourceWord_project prepared one triangles index 1 false
  have first := congrArg (fun edges : List (OrientedEdge prepared.triangleVertexCount) => edges.head?) original
  change some ((finiteSource prepared index).project (fun source => (triangles.get source).val)) =
    some (⟨finitePole prepared, equatorVertex prepared index 2⟩ : OrientedEdge prepared.triangleVertexCount) at first
  exact Option.some.inj first

/-- That same original increment is the first occurrence of the retained south-sector source word. -/
theorem finiteSource_prefix (prepared : curve.CellPreparation) (index : Position prepared) :
    sourceWord prepared index 1 false =
      finiteSource prepared index ::
        [⟨triangleSource prepared index 1 false, 2, 0⟩, ⟨triangleSource prepared index 1 false, 0, 1⟩] := by
  rfl

/-- The original midpoint-to-infinity source in the upper base-one hemisphere sector. -/
def infinitySource (prepared : curve.CellPreparation) (index : Position prepared) :
    SourceEdge prepared.triangleCount :=
  ⟨triangleSource prepared index 1 true, 1, 2⟩

/-- That same original source projects from the retained labelled midpoint to its infinity pole. -/
theorem infinitySource_project (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    {pairs : prepared.TrianglePairs} (triangles : pairs.Triangles) (index : Position prepared) :
    (infinitySource prepared index).project (fun source => (triangles.get source).val) =
      ⟨equatorVertex prepared index 2, infinityPole prepared⟩ := by
  have original := sourceWord_project prepared one triangles index 1 true
  have final := congrArg
    (fun edges : List (OrientedEdge prepared.triangleVertexCount) => edges.tail.tail.head?) original
  change some ((infinitySource prepared index).project (fun source => (triangles.get source).val)) =
    some (⟨equatorVertex prepared index 2, infinityPole prepared⟩ : OrientedEdge prepared.triangleVertexCount) at final
  exact Option.some.inj final

/-- The midpoint-to-infinity increment is the last occurrence in the same original north-sector source word. -/
theorem infinitySource_suffix (prepared : curve.CellPreparation) (index : Position prepared) :
    sourceWord prepared index 1 true =
      [⟨triangleSource prepared index 1 true, 2, 0⟩, ⟨triangleSource prepared index 1 true, 0, 1⟩,
        infinitySource prepared index] := by
  rfl

/-- The two actual original half-edge sources join at the SAME retained midpoint label. -/
theorem finite_infinity_join (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    {pairs : prepared.TrianglePairs} (triangles : pairs.Triangles) (index : Position prepared) :
    ((finiteSource prepared index).project (fun source => (triangles.get source).val)).finish =
      ((infinitySource prepared index).project (fun source => (triangles.get source).val)).start :=
  (congrArg OrientedEdge.finish (finiteSource_project prepared one triangles index)).trans
    (congrArg OrientedEdge.start (infinitySource_project prepared one triangles index)).symm

/-- The same original vertices read as a positive pole-sector triangle.

This is a tuple view of the retained source's explicit cyclic corner
rotation. It has the ORIGINAL subdivision's vertex type and is never used
as another source bank or replacement triangle enumeration.
-/
def sectorTriangle (prepared : curve.CellPreparation) (index : Position prepared) (slot : Fin 4)
    (north : Bool) : OrientedTriangle prepared.triangleVertexCount :=
  let following := equatorNext prepared index slot
  let vertices := if north then (infinityPole prepared, equatorVertex prepared index slot,
    equatorVertex prepared following.1 following.2)
    else (finitePole prepared, equatorVertex prepared following.1 following.2,
      equatorVertex prepared index slot)
  ⟨vertices.1, vertices.2.1, vertices.2.2⟩

/-- Read the pole and the two ordered equator vertices of the same sector triangle.

The three vertices are on the original triangle label type. The north
sector traverses the equator forward, and the south sector traverses it
backward.
-/
theorem sectorTriangle_eq (prepared : curve.CellPreparation) (index : Position prepared) (slot : Fin 4)
    (north : Bool) :
    sectorTriangle prepared index slot north =
      let following := equatorNext prepared index slot
      if north then
        ⟨infinityPole prepared, equatorVertex prepared index slot, equatorVertex prepared following.1 following.2⟩
      else
        ⟨finitePole prepared, equatorVertex prepared following.1 following.2, equatorVertex prepared index slot⟩ := by
  cases north <;> rfl

/-- Read an original source corner in that same triangle's specified positive cyclic rotation. -/
def sourceCorner (slot : Fin 4) (north : Bool) (original : Fin 3) : Fin 3 :=
  if rotateOnce slot north then Predecessor.cyclicPredecessor (by decide) original
  else Successor.cyclicSuccessor (by decide) original

/-- Every original corner retains its original vertex through the explicit sector-coordinate readback. -/
theorem sourceCorner_read (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    {pairs : prepared.TrianglePairs} (triangles : pairs.Triangles)
    (index : Position prepared) (slot : Fin 4) (north : Bool) (original : Fin 3) :
    corner (triangles.get (triangleSource prepared index slot north)).val original =
      corner (sectorTriangle prepared index slot north) (sourceCorner slot north original) := by
  have vertices := triangle_vertices prepared one triangles index slot north
  rcases side_cases original with zero | first | last
  · subst original
    cases rotation : rotateOnce slot north
    · simpa only [-eq_self, -iff_self, rotatedVertices, rotation, sectorTriangle, sourceCorner, corner,
        Predecessor.cyclicPredecessor, Successor.cyclicSuccessor,
      (show (0 : Fin 3).val = 0 from rfl),
      (show (1 : Fin 3).val = 1 from rfl),
      (show (2 : Fin 3).val = 2 from rfl),
      ite_eq_left (show (0 : Nat) = 0 from rfl),
      ite_eq_left (show (1 : Nat) = 1 from rfl),
      ite_eq_right (by decide : (0 : Nat) ≠ 1),
      ite_eq_right (by decide : (1 : Nat) ≠ 0),
      ite_eq_right (by decide : (2 : Nat) ≠ 0),
      ite_eq_right (by decide : (2 : Nat) ≠ 1),
      ite_eq_left (show (true : Bool) = true from rfl),
      ite_eq_right (by decide : (false : Bool) ≠ true),
      Nat.reduceAdd,
      Nat.reduceSub,
      dite_eq_left (show (0 : Nat) = 0 from rfl),
      dite_eq_right (by decide : (1 : Nat) ≠ 0),
      dite_eq_right (by decide : (2 : Nat) ≠ 0),
      dite_eq_left (by decide : (0 : Nat) + 1 < 3),
      dite_eq_left (by decide : (1 : Nat) + 1 < 3),
      dite_eq_right (by decide : ¬(2 : Nat) + 1 < 3)] using
          congrArg (fun triple : Fin prepared.triangleVertexCount ×
            Fin prepared.triangleVertexCount × Fin prepared.triangleVertexCount => triple.2.1) vertices
    · simpa only [-eq_self, -iff_self, rotatedVertices, rotation, sectorTriangle, sourceCorner, corner,
        Predecessor.cyclicPredecessor, Successor.cyclicSuccessor,
      (show (0 : Fin 3).val = 0 from rfl),
      (show (1 : Fin 3).val = 1 from rfl),
      (show (2 : Fin 3).val = 2 from rfl),
      ite_eq_left (show (0 : Nat) = 0 from rfl),
      ite_eq_left (show (1 : Nat) = 1 from rfl),
      ite_eq_right (by decide : (0 : Nat) ≠ 1),
      ite_eq_right (by decide : (1 : Nat) ≠ 0),
      ite_eq_right (by decide : (2 : Nat) ≠ 0),
      ite_eq_right (by decide : (2 : Nat) ≠ 1),
      ite_eq_left (show (true : Bool) = true from rfl),
      ite_eq_right (by decide : (false : Bool) ≠ true),
      Nat.reduceAdd,
      Nat.reduceSub,
      dite_eq_left (show (0 : Nat) = 0 from rfl),
      dite_eq_right (by decide : (1 : Nat) ≠ 0),
      dite_eq_right (by decide : (2 : Nat) ≠ 0),
      dite_eq_left (by decide : (0 : Nat) + 1 < 3),
      dite_eq_left (by decide : (1 : Nat) + 1 < 3),
      dite_eq_right (by decide : ¬(2 : Nat) + 1 < 3)] using
          congrArg (fun triple : Fin prepared.triangleVertexCount ×
            Fin prepared.triangleVertexCount × Fin prepared.triangleVertexCount => triple.2.2) vertices
  · subst original
    cases rotation : rotateOnce slot north
    · simpa only [-eq_self, -iff_self, rotatedVertices, rotation, sectorTriangle, sourceCorner, corner,
        Predecessor.cyclicPredecessor, Successor.cyclicSuccessor,
      (show (0 : Fin 3).val = 0 from rfl),
      (show (1 : Fin 3).val = 1 from rfl),
      (show (2 : Fin 3).val = 2 from rfl),
      ite_eq_left (show (0 : Nat) = 0 from rfl),
      ite_eq_left (show (1 : Nat) = 1 from rfl),
      ite_eq_right (by decide : (0 : Nat) ≠ 1),
      ite_eq_right (by decide : (1 : Nat) ≠ 0),
      ite_eq_right (by decide : (2 : Nat) ≠ 0),
      ite_eq_right (by decide : (2 : Nat) ≠ 1),
      ite_eq_left (show (true : Bool) = true from rfl),
      ite_eq_right (by decide : (false : Bool) ≠ true),
      Nat.reduceAdd,
      Nat.reduceSub,
      dite_eq_left (show (0 : Nat) = 0 from rfl),
      dite_eq_right (by decide : (1 : Nat) ≠ 0),
      dite_eq_right (by decide : (2 : Nat) ≠ 0),
      dite_eq_left (by decide : (0 : Nat) + 1 < 3),
      dite_eq_left (by decide : (1 : Nat) + 1 < 3),
      dite_eq_right (by decide : ¬(2 : Nat) + 1 < 3)] using
          congrArg (fun triple : Fin prepared.triangleVertexCount ×
            Fin prepared.triangleVertexCount × Fin prepared.triangleVertexCount => triple.2.2) vertices
    · simpa only [-eq_self, -iff_self, rotatedVertices, rotation, sectorTriangle, sourceCorner, corner,
        Predecessor.cyclicPredecessor, Successor.cyclicSuccessor,
      (show (0 : Fin 3).val = 0 from rfl),
      (show (1 : Fin 3).val = 1 from rfl),
      (show (2 : Fin 3).val = 2 from rfl),
      ite_eq_left (show (0 : Nat) = 0 from rfl),
      ite_eq_left (show (1 : Nat) = 1 from rfl),
      ite_eq_right (by decide : (0 : Nat) ≠ 1),
      ite_eq_right (by decide : (1 : Nat) ≠ 0),
      ite_eq_right (by decide : (2 : Nat) ≠ 0),
      ite_eq_right (by decide : (2 : Nat) ≠ 1),
      ite_eq_left (show (true : Bool) = true from rfl),
      ite_eq_right (by decide : (false : Bool) ≠ true),
      Nat.reduceAdd,
      Nat.reduceSub,
      dite_eq_left (show (0 : Nat) = 0 from rfl),
      dite_eq_right (by decide : (1 : Nat) ≠ 0),
      dite_eq_right (by decide : (2 : Nat) ≠ 0),
      dite_eq_left (by decide : (0 : Nat) + 1 < 3),
      dite_eq_left (by decide : (1 : Nat) + 1 < 3),
      dite_eq_right (by decide : ¬(2 : Nat) + 1 < 3)] using
          congrArg (fun triple : Fin prepared.triangleVertexCount ×
            Fin prepared.triangleVertexCount × Fin prepared.triangleVertexCount => triple.1) vertices
  · subst original
    cases rotation : rotateOnce slot north
    · simpa only [-eq_self, -iff_self, rotatedVertices, rotation, sectorTriangle, sourceCorner, corner,
        Predecessor.cyclicPredecessor, Successor.cyclicSuccessor,
      (show (0 : Fin 3).val = 0 from rfl),
      (show (1 : Fin 3).val = 1 from rfl),
      (show (2 : Fin 3).val = 2 from rfl),
      ite_eq_left (show (0 : Nat) = 0 from rfl),
      ite_eq_left (show (1 : Nat) = 1 from rfl),
      ite_eq_right (by decide : (0 : Nat) ≠ 1),
      ite_eq_right (by decide : (1 : Nat) ≠ 0),
      ite_eq_right (by decide : (2 : Nat) ≠ 0),
      ite_eq_right (by decide : (2 : Nat) ≠ 1),
      ite_eq_left (show (true : Bool) = true from rfl),
      ite_eq_right (by decide : (false : Bool) ≠ true),
      Nat.reduceAdd,
      Nat.reduceSub,
      dite_eq_left (show (0 : Nat) = 0 from rfl),
      dite_eq_right (by decide : (1 : Nat) ≠ 0),
      dite_eq_right (by decide : (2 : Nat) ≠ 0),
      dite_eq_left (by decide : (0 : Nat) + 1 < 3),
      dite_eq_left (by decide : (1 : Nat) + 1 < 3),
      dite_eq_right (by decide : ¬(2 : Nat) + 1 < 3)] using
          congrArg (fun triple : Fin prepared.triangleVertexCount ×
            Fin prepared.triangleVertexCount × Fin prepared.triangleVertexCount => triple.1) vertices
    · simpa only [-eq_self, -iff_self, rotatedVertices, rotation, sectorTriangle, sourceCorner, corner,
        Predecessor.cyclicPredecessor, Successor.cyclicSuccessor,
      (show (0 : Fin 3).val = 0 from rfl),
      (show (1 : Fin 3).val = 1 from rfl),
      (show (2 : Fin 3).val = 2 from rfl),
      ite_eq_left (show (0 : Nat) = 0 from rfl),
      ite_eq_left (show (1 : Nat) = 1 from rfl),
      ite_eq_right (by decide : (0 : Nat) ≠ 1),
      ite_eq_right (by decide : (1 : Nat) ≠ 0),
      ite_eq_right (by decide : (2 : Nat) ≠ 0),
      ite_eq_right (by decide : (2 : Nat) ≠ 1),
      ite_eq_left (show (true : Bool) = true from rfl),
      ite_eq_right (by decide : (false : Bool) ≠ true),
      Nat.reduceAdd,
      Nat.reduceSub,
      dite_eq_left (show (0 : Nat) = 0 from rfl),
      dite_eq_right (by decide : (1 : Nat) ≠ 0),
      dite_eq_right (by decide : (2 : Nat) ≠ 0),
      dite_eq_left (by decide : (0 : Nat) + 1 < 3),
      dite_eq_left (by decide : (1 : Nat) + 1 < 3),
      dite_eq_right (by decide : ¬(2 : Nat) + 1 < 3)] using
          congrArg (fun triple : Fin prepared.triangleVertexCount ×
            Fin prepared.triangleVertexCount × Fin prepared.triangleVertexCount => triple.2.1) vertices

/-- Interpret an ORIGINAL source increment by its same retained pole sector and exact original corner indices. -/
def sectorEdge (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    (source : SourceEdge prepared.triangleCount) : OrientedEdge prepared.triangleVertexCount :=
  let selected := locateSource prepared one source.source
  let actual := sectorTriangle prepared selected.1.1 selected.1.2 selected.2
  ⟨corner actual (sourceCorner selected.1.2 selected.2 source.first),
    corner actual (sourceCorner selected.1.2 selected.2 source.last)⟩

/-- Every original signed source increment projects to the SAME original edge under the sector interpretation. -/
theorem sourceEdge_project (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    {pairs : prepared.TrianglePairs} (triangles : pairs.Triangles)
    (source : SourceEdge prepared.triangleCount) :
    source.project (fun index => (triangles.get index).val) = sectorEdge prepared one source := by
  let selected := locateSource prepared one source.source
  have first := sourceCorner_read prepared one triangles selected.1.1 selected.1.2 selected.2 source.first
  have last := sourceCorner_read prepared one triangles selected.1.1 selected.1.2 selected.2 source.last
  have original := triangleSource_locateSource prepared one source.source
  change triangleSource prepared selected.1.1 selected.1.2 selected.2 = source.source at original
  rewrite [original] at first last
  exact congrArg₂ OrientedEdge.mk first last

/-- The complete original source word keeps every occurrence and sign in the same sector interpretation. -/
theorem sourceWord_map (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    {pairs : prepared.TrianglePairs} (triangles : pairs.Triangles)
    (sources : List (SourceEdge prepared.triangleCount)) :
    sources.map (fun source => source.project (fun index => (triangles.get index).val)) =
      sources.map (sectorEdge prepared one) :=
  Map.map_congr_left (fun source _ => sourceEdge_project prepared one triangles source)

section SourceClockReadings

open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational

/-- Read the SAME original increment's two ordered clocks through its proved original source/corner correspondence. -/
@[expose] def sourceClocks (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    (source : SourceEdge prepared.triangleCount) (time : Rational) :
    Rational × Rational :=
  let selected := locateSource prepared one source.source
  let first := sourceCorner selected.1.2 selected.2 source.first
  let last := sourceCorner selected.1.2 selected.2 source.last
  SourceEdge.cornerClocks first last time

/-- Every original signed or stationary increment keeps both unit-clock bounds in its same source interpretation. -/
theorem sourceClocks_unit (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    (source : SourceEdge prepared.triangleCount) {time : Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) :
    (0 ≤ (sourceClocks prepared one source time).1 ∧ (sourceClocks prepared one source time).1 ≤ 1) ∧
      (0 ≤ (sourceClocks prepared one source time).2 ∧ (sourceClocks prepared one source time).2 ≤ 1) :=
  SourceEdge.cornerClocks_unit _ _ unit

/-- Reversing an ORIGINAL source uses the reversed SAME clock without changing its decoded source or owner. -/
theorem sourceClocks_reverse (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    (source : SourceEdge prepared.triangleCount) (time : Rational) :
    sourceClocks prepared one source.reverse (1 - time) = sourceClocks prepared one source time :=
  SourceEdge.cornerClocks_reverse _ _ time

/-- The complete affine span reads the actual SAME original vertex-value bank through the source-clock map.

The supplied original triangle bank and supplied vertex values remain
inputs. This is a pointwise span readback; it does not identify a chosen
coordinate placement with a physical frame or a named-path program.
-/
theorem sourceClocks_span (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    {pairs : prepared.TrianglePairs} (triangles : pairs.Triangles)
    (values : Fin prepared.triangleVertexCount → Canonical)
    (source : SourceEdge prepared.triangleCount) (time : Rational) :
    let selected := locateSource prepared one source.source
    let sector := sectorTriangle prepared selected.1.1 selected.1.2 selected.2
    let actual := source.project (fun index => (triangles.get index).val)
    Affine.Triangle.point
        (values sector.first) (values sector.second) (values sector.third)
        (sourceClocks prepared one source time).1 (sourceClocks prepared one source time).2 =
      Affine.line (values actual.start) (values actual.finish - values actual.start) time := by
  let selected := locateSource prepared one source.source
  let sector := sectorTriangle prepared selected.1.1 selected.1.2 selected.2
  let localValues := vectorOfFn (fun index : Fin 3 => values (corner sector index))
  let first := sourceCorner selected.1.2 selected.2 source.first
  let last := sourceCorner selected.1.2 selected.2 source.last
  have localRead (index : Fin 3) : localValues index = values (corner sector index) :=
    vectorOfFn_apply _ index
  have zeroRead : localValues 0 = values sector.first :=
    (localRead 0).trans (congrArg values (show corner sector 0 = sector.first from rfl))
  have oneRead : localValues 1 = values sector.second :=
    (localRead 1).trans (congrArg values (show corner sector 1 = sector.second from rfl))
  have twoRead : localValues 2 = values sector.third :=
    (localRead 2).trans (congrArg values (show corner sector 2 = sector.third from rfl))
  have span := SourceEdge.cornerClocks_span first last localValues time
  rewrite [zeroRead, oneRead, twoRead, localRead first, localRead last] at span
  have original := sourceEdge_project prepared one triangles source
  have start := congrArg (fun edge : OrientedEdge prepared.triangleVertexCount => values edge.start) original
  have finish := congrArg (fun edge : OrientedEdge prepared.triangleVertexCount => values edge.finish) original
  exact span.trans (congrArg₂ (fun start finish : Canonical =>
    Affine.line start (finish - start) time) start.symm finish.symm)

end SourceClockReadings

/-- Every original sector boundary keeps exactly its three ordered source occurrences. -/
theorem sourceWord_length (prepared : curve.CellPreparation) (index : Position prepared) (slot : Fin 4)
    (north : Bool) : (sourceWord prepared index slot north).length = 3 := by
  unfold sourceWord
  split <;> rfl

/-- Read one bounded occurrence of the original retained sector source word. -/
def sourceWordEntry (prepared : curve.CellPreparation) (index : Position prepared) (slot : Fin 4)
    (north : Bool) (entry : Fin 3) : SourceEdge prepared.triangleCount :=
  (sourceWord prepared index slot north)[entry.val]'
    (entry.isLt.trans_eq (sourceWord_length prepared index slot north).symm)

/-- A bounded source occurrence projects to the same original directed pole-sector boundary edge.

The supplied triangle bank remains the owner of both endpoints. This
readback follows the original complete source word and its explicit
bounded occurrence; no coordinate or source ID is reconstructed.
-/
theorem sourceWordEntry_project (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    {pairs : prepared.TrianglePairs} (triangles : pairs.Triangles)
    (index : Position prepared) (slot : Fin 4) (north : Bool) (entry : Fin 3) :
    (sourceWordEntry prepared index slot north entry).project (fun source => (triangles.get source).val) =
      (let following := equatorNext prepared index slot
       let pole := if north then infinityPole prepared else finitePole prepared
       let first := if north then equatorVertex prepared index slot
         else equatorVertex prepared following.1 following.2
       let last := if north then equatorVertex prepared following.1 following.2
         else equatorVertex prepared index slot
       ([⟨pole, first⟩, ⟨first, last⟩, ⟨last, pole⟩] :
         List (OrientedEdge prepared.triangleVertexCount)))[entry.val]'entry.isLt := by
  let sources := sourceWord prepared index slot north
  let project := fun source : SourceEdge prepared.triangleCount =>
    source.project (fun source => (triangles.get source).val)
  have bound : entry.val < sources.length :=
    entry.isLt.trans_eq (sourceWord_length prepared index slot north).symm
  have mappedBound : entry.val < (sources.map project).length :=
    bound.trans_eq (Map.length_map project sources).symm
  have mapped := Map.getElem_map project sources entry.val bound mappedBound
  have original := _root_.getElem_congr (sourceWord_project prepared one triangles index slot north)
    (i := entry.val) (j := entry.val) rfl mappedBound
  exact mapped.symm.trans original

/-- Read the actual north or south source occurrence traversing its retained equator edge clockwise.

The southern occurrence is reversed within its same original triangle.
Both original source IDs remain available for the two incident sectors;
neither is replaced by an endpoint-labelled edge.
-/
def equatorSource (prepared : curve.CellPreparation) (index : Position prepared) (slot : Fin 4)
    (north : Bool) : SourceEdge prepared.triangleCount :=
  if north then sourceWordEntry prepared index slot true 1
  else (sourceWordEntry prepared index slot false 1).reverse

/-- Both original sector occurrences traverse the same directed original equator edge. -/
theorem equatorSource_project (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    {pairs : prepared.TrianglePairs} (triangles : pairs.Triangles)
    (index : Position prepared) (slot : Fin 4) (north : Bool) :
    (equatorSource prepared index slot north).project (fun source => (triangles.get source).val) =
      let following := equatorNext prepared index slot
      ⟨equatorVertex prepared index slot, equatorVertex prepared following.1 following.2⟩ := by
  cases north with
  | false =>
      exact ((sourceWordEntry prepared index slot false 1).project_reverse
        (fun source => (triangles.get source).val)).trans
        (congrArg (fun edge : OrientedEdge prepared.triangleVertexCount => edge.reverse)
          (sourceWordEntry_project prepared one triangles index slot false 1))
  | true => exact sourceWordEntry_project prepared one triangles index slot true 1

/-- Read an actual original pole-to-equator or equator-to-infinity radial source occurrence. -/
def radialSource (prepared : curve.CellPreparation) (index : Position prepared) (slot : Fin 4)
    (north : Bool) : SourceEdge prepared.triangleCount :=
  if north then (sourceWordEntry prepared index slot true 0).reverse
  else (sourceWordEntry prepared index slot false 2).reverse

/-- The retained radial occurrence has its original finite or infinity pole and equator endpoint. -/
theorem radialSource_project (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    {pairs : prepared.TrianglePairs} (triangles : pairs.Triangles)
    (index : Position prepared) (slot : Fin 4) (north : Bool) :
    (radialSource prepared index slot north).project (fun source => (triangles.get source).val) =
      if north then ⟨equatorVertex prepared index slot, infinityPole prepared⟩
      else ⟨finitePole prepared, equatorVertex prepared index slot⟩ := by
  cases north with
  | false =>
      exact ((sourceWordEntry prepared index slot false 2).project_reverse
        (fun source => (triangles.get source).val)).trans
        (congrArg (fun edge : OrientedEdge prepared.triangleVertexCount => edge.reverse)
          (sourceWordEntry_project prepared one triangles index slot false 2))
  | true =>
      exact ((sourceWordEntry prepared index slot true 0).project_reverse
        (fun source => (triangles.get source).val)).trans
        (congrArg (fun edge : OrientedEdge prepared.triangleVertexCount => edge.reverse)
          (sourceWordEntry_project prepared one triangles index slot true 0))

/-- Orient the same retained equator source back to its original positive sector occurrence. -/
theorem equatorSource_entry (prepared : curve.CellPreparation) (index : Position prepared) (slot : Fin 4)
    (north : Bool) :
    (if north then equatorSource prepared index slot north
      else (equatorSource prepared index slot north).reverse) =
        sourceWordEntry prepared index slot north 1 := by
  cases north with
  | false => exact SourceEdge.reverse_reverse (sourceWordEntry prepared index slot false 1)
  | true => rfl

/-- Reversing the same retained radial source recovers its original positive sector occurrence. -/
theorem radialSource_entry (prepared : curve.CellPreparation) (index : Position prepared) (slot : Fin 4)
    (north : Bool) :
    (radialSource prepared index slot north).reverse =
      sourceWordEntry prepared index slot north (if north then 0 else 2) := by
  cases north with
  | false => exact SourceEdge.reverse_reverse (sourceWordEntry prepared index slot false 2)
  | true => exact SourceEdge.reverse_reverse (sourceWordEntry prepared index slot true 0)

/-- The original finite sector boundary is the next radial word, reversed equator word and reversed current radial word.

All three projected pieces retain their original incident triangle
sources. Their cyclic order follows the existing source-word theorem;
no source IDs are identified merely because their endpoints coincide.
-/
theorem finite_boundary_project (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    {pairs : prepared.TrianglePairs} (triangles : pairs.Triangles)
    (index : Position prepared) (slot : Fin 4) :
    (sourceWord prepared index slot false).map (fun source => source.project (fun i => (triangles.get i).val)) =
      let following := equatorNext prepared index slot
      [(radialSource prepared following.1 following.2 false).project (fun i => (triangles.get i).val),
        ((equatorSource prepared index slot false).project (fun i => (triangles.get i).val)).reverse,
        ((radialSource prepared index slot false).project (fun i => (triangles.get i).val)).reverse] := by
  let following := equatorNext prepared index slot
  change (sourceWord prepared index slot false).map
      (fun source => source.project (fun i => (triangles.get i).val)) =
    [(radialSource prepared following.1 following.2 false).project (fun i => (triangles.get i).val),
      ((equatorSource prepared index slot false).project (fun i => (triangles.get i).val)).reverse,
      ((radialSource prepared index slot false).project (fun i => (triangles.get i).val)).reverse]
  rewrite [sourceWord_project prepared one triangles index slot false,
    radialSource_project prepared one triangles following.1 following.2 false,
    equatorSource_project prepared one triangles index slot false,
    radialSource_project prepared one triangles index slot false]
  rfl

/-- The original north sector boundary is the reversed current radial, forward equator and next radial word.

Every projected piece retains its own original incident triangle source.
The complete cyclic order is inherited from the original source word;
no equal endpoint pair is used to identify different source IDs.
-/
theorem north_boundary_project (prepared : curve.CellPreparation) (one : curve.polynomial.natDegree = 1)
    {pairs : prepared.TrianglePairs} (triangles : pairs.Triangles)
    (index : Position prepared) (slot : Fin 4) :
    (sourceWord prepared index slot true).map (fun source => source.project (fun i => (triangles.get i).val)) =
      let following := equatorNext prepared index slot
      [((radialSource prepared index slot true).project (fun i => (triangles.get i).val)).reverse,
        (equatorSource prepared index slot true).project (fun i => (triangles.get i).val),
        (radialSource prepared following.1 following.2 true).project (fun i => (triangles.get i).val)] := by
  let following := equatorNext prepared index slot
  change (sourceWord prepared index slot true).map
      (fun source => source.project (fun i => (triangles.get i).val)) =
    [((radialSource prepared index slot true).project (fun i => (triangles.get i).val)).reverse,
      (equatorSource prepared index slot true).project (fun i => (triangles.get i).val),
      (radialSource prepared following.1 following.2 true).project (fun i => (triangles.get i).val)]
  rewrite [sourceWord_project prepared one triangles index slot true,
    radialSource_project prepared one triangles index slot true,
    equatorSource_project prepared one triangles index slot true,
    radialSource_project prepared one triangles following.1 following.2 true]
  rfl

end Linear

end

end Purelib.Curves.Superelliptic.Curve.CellPreparation
