module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence
public import Purelib.Geometry.Surfaces.Triangulation.Face.Insertion
public import Purelib.Geometry.Surfaces.Triangulation.Face.EdgeSplit
public import Purelib.Geometry.Surfaces.Triangulation.FaceBank
public import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.Gluing
import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.OldVertexLink
import Purelib.Data.Vector.Basic

/-! # Metric refinement of original face occurrences

Each local construction starts with the original face cache, inserts its
rational barycenter, and splits each resulting edge at its midpoint.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Gluing OccurrenceIncidence)
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
  (childCount child parentCorner parentCorner_child childSide childSide_child triangulation
    targetIncidence targetRawSlot targetRawSlot_interior targetRawSlot_spoke targetCorner_rawSlot
    internalEdges_length boolIndex childCorner rawCorner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {inputs : VectorData FaceData faceCount}

/-- The rational barycenter retains all three original chart vertices with equal positive weights. -/
@[expose] def center (data : FaceData) : InteriorPoint (data.points 0) (data.points 1) (data.points 2) :=
  InteriorPoint.ofWeights _ _ _ (1 / 3 : Rational) (1 / 3 : Rational) (1 / 3 : Rational)
    (by decide) (by decide) (by decide) (by decide)

/-- Insert the retained barycenter into the actual original cached face. -/
@[expose] def insertion (bank : FaceBank owner inputs) (index : Fin faceCount) :
    Face.Insertion (bank.get index) (center (inputs index)) :=
  Face.Insertion.ofInterior (bank.get index) (center (inputs index))

/-- Adopt a supplied insertion triangle and its shared edge caches under its original face index. -/
@[expose] def insertedFaceOf (bank : FaceBank owner inputs) (index : Fin faceCount)
    (value : Face.Insertion (bank.get index) (center (inputs index))) (position : Fin 3) :
    Face owner index ((inputs index).child (center (inputs index)).point position) :=
  let triangle := value.triangle position
  Face.ofCaches (bank.get index).positive (value.oriented position) triangle
    (vectorOfFn triangle.directionAt) (vectorOfFn_apply triangle.directionAt)
    (value.quadrances position) (value.quadrance_eq position)

/-- Adopt the computed insertion triangle and its original edge caches. -/
@[expose] def insertedFace (bank : FaceBank owner inputs) (index : Fin faceCount) (position : Fin 3) :
    Face owner index ((inputs index).child (center (inputs index)).point position) :=
  insertedFaceOf bank index (insertion bank index) position

/-- An insertion child retains the original outgoing edge quadrance. -/
theorem insertedFace_original_quadrance (bank : FaceBank owner inputs) (index : Fin faceCount)
    (position : Fin 3) : (insertedFace bank index position).quadrances 0 =
      (bank.get index).quadrances position := by rfl

/-- The midpoint of an inserted child's original edge retains its two original endpoints. -/
@[expose] def midpoint (data : FaceData) (position : Fin 3) :
    Point.SegmentPoint ((data.child (center data).point position).points 0)
      ((data.child (center data).point position).points 1) :=
  Point.SegmentPoint.ofFraction _ _ (1 / 2 : Rational) (by decide) (by decide)

/-- The target chart at the actual encoded original corner and child side. -/
@[expose] def targetData (owner : Stokes.Triangulation vertexCount faceCount)
    (inputs : VectorData FaceData faceCount) (index : Fin (childCount owner)) : FaceData :=
  let corner := parentCorner index
  let original := inputs corner.face
  (original.child (center original).point corner.position).edgeChild 0
    (midpoint original corner.position).point (childSide index)

/-- Materialize every target chart in the original occurrence refinement order. -/
@[expose] def targetInputs (owner : Stokes.Triangulation vertexCount faceCount)
    (inputs : VectorData FaceData faceCount) : VectorData FaceData (childCount owner) :=
  vectorOfFn (targetData owner inputs)

section Nonempty

variable {remaining : Nat} {source : Stokes.Triangulation vertexCount (remaining + 1)}
  {sourceInputs : VectorData FaceData (remaining + 1)}

set_option genInjectivity false in
/-- The actual insertion and the three midpoint splits of one original face.

Each split is stored once against the same insertion and original face, so
both children consume the identical retained local subdivision.
-/
structure Local (bank : FaceBank source sourceInputs) (index : Fin (remaining + 1)) where
  /-- The original face's cached barycentric insertion. -/
  insertion : Face.Insertion (bank.get index) (center (sourceInputs index))
  /-- The three original-edge splits, indexed by their original corner position. -/
  splits : DependentVector (fun position : Fin 3 =>
    Face.EdgeSplit (insertedFaceOf bank index insertion position) 0 (midpoint (sourceInputs index) position))

namespace Local

/-- Compute and store the insertion and its three midpoint splits once. -/
@[expose] def ofFace (bank : FaceBank source sourceInputs) (index : Fin (remaining + 1)) : Local bank index :=
  let value := Refinement.insertion bank index
  { insertion := value
    splits := DependentVector.ofFn (fun position =>
      Face.EdgeSplit.ofSegment (insertedFaceOf bank index value position) 0 (midpoint (sourceInputs index) position)) }

/-- Read the stored split at its original corner position. -/
@[expose] def split {bank : FaceBank source sourceInputs} {index : Fin (remaining + 1)}
    (value : Local bank index) (position : Fin 3) :
    Face.EdgeSplit (insertedFaceOf bank index value.insertion position) 0 (midpoint (sourceInputs index) position) :=
  value.splits.get position

/-- Each stored half-edge quadrance scales the exact original face edge cache. -/
theorem split_half_quadrance {bank : FaceBank source sourceInputs} {index : Fin (remaining + 1)}
    (value : Local bank index) (position : Fin 3) (half : Fin 2) :
    (value.split position).halfQuadrances half =
      (if half.val = 0 then (1 / 2 : Rational) else 1 - 1 / 2) ^ 2 *
        (bank.get index).quadrances position := by
  rewrite [(value.split position).half_eq]
  rfl

/-- Store the local subdivisions for all original faces at their original indices. -/
@[expose] def bank (original : FaceBank source sourceInputs) :
    DependentVector (fun index => Local original index) :=
  DependentVector.ofFn (ofFace original)

end Local

/-- Adopt a stored local split's actual triangle and direction and quadrance caches at its target index. -/
@[expose] def targetFace {gluing : Gluing source} (incidence : OccurrenceIncidence gluing)
    (bank : FaceBank source sourceInputs) (locals : DependentVector (fun index => Local bank index))
    (index : Fin (childCount source)) :
    Face (triangulation incidence) index (targetInputs source sourceInputs index) := by
  let corner := parentCorner index
  let value := (locals.get corner.face).split corner.position
  let half := childSide index
  let prepared : Face (triangulation incidence) index (targetData source sourceInputs index) :=
    Face.ofCaches (bank.get corner.face).positive (value.oriented half) (value.triangle half)
      (value.directions half) (value.directions_readback half) (value.quadrances half) (value.quadrance_eq half)
  exact Face.castData (vectorOfFn_apply (targetData source sourceInputs) index).symm prepared

/-- Materialize the actual target faces while consuming the supplied original-index local caches. -/
@[expose] def targetBank {gluing : Gluing source} (incidence : OccurrenceIncidence gluing)
    (bank : FaceBank source sourceInputs) (locals : DependentVector (fun index => Local bank index)) :
    FaceBank (triangulation incidence) (targetInputs source sourceInputs) :=
  FaceBank.ofFaces (targetFace incidence bank locals)

/-- The target bank reads the exact quadrance cache of the saved original-corner split. -/
theorem targetBank_quadrances {gluing : Gluing source} (incidence : OccurrenceIncidence gluing)
    (bank : FaceBank source sourceInputs) (locals : DependentVector (fun index => Local bank index))
    (index : Fin (childCount source)) :
    ((targetBank incidence bank locals).get index).quadrances =
      ((locals.get (parentCorner index).face).split (parentCorner index).position).quadrances (childSide index) := by
  unfold targetBank
  rewrite [FaceBank.ofFaces_get]
  unfold targetFace
  dsimp only
  rewrite (config := {transparency := .default}) [Face.castData_quadrances]
  rfl

/-- The target bank adopts the actual saved split triangle at the target index. -/
theorem targetBank_triangle {gluing : Gluing source} (incidence : OccurrenceIncidence gluing)
    (bank : FaceBank source sourceInputs) (locals : DependentVector (fun index => Local bank index))
    (index : Fin (childCount source)) :
    HEq ((targetBank incidence bank locals).get index).triangle
      (((locals.get (parentCorner index).face).split (parentCorner index).position).triangle (childSide index)) := by
  unfold targetBank
  rewrite [FaceBank.ofFaces_get]
  unfold targetFace
  exact Face.castData_triangle _ _

/-- The target bank adopts the actual saved split direction cache at the target index. -/
theorem targetBank_directions {gluing : Gluing source} (incidence : OccurrenceIncidence gluing)
    (bank : FaceBank source sourceInputs) (locals : DependentVector (fun index => Local bank index))
    (index : Fin (childCount source)) :
    HEq ((targetBank incidence bank locals).get index).directions
      (((locals.get (parentCorner index).face).split (parentCorner index).position).directions (childSide index)) := by
  unfold targetBank
  rewrite [FaceBank.ofFaces_get]
  unfold targetFace
  exact Face.castData_directions _ _

/-- At a child occurrence the target bank adopts the indexed original corner's saved split. -/
theorem targetBank_child_quadrances {gluing : Gluing source} (incidence : OccurrenceIncidence gluing)
    (bank : FaceBank source sourceInputs) (locals : DependentVector (fun index => Local bank index))
    (corner : Corner source) (side : Fin 2) :
    ((targetBank incidence bank locals).get (child corner side)).quadrances =
      ((locals.get corner.face).split corner.position).quadrances side := by
  rewrite [targetBank_quadrances, parentCorner_child, childSide_child]
  rfl

/-- Both sides of the midpoint-to-center spoke use the same saved split quadrance. -/
theorem targetBank_midpoint_spoke {gluing : Gluing source} (incidence : OccurrenceIncidence gluing)
    (bank : FaceBank source sourceInputs) (locals : DependentVector (fun index => Local bank index))
    (corner : Corner source) :
    ((targetBank incidence bank locals).get (child corner 0)).quadrances 1 =
      ((targetBank incidence bank locals).get (child corner 1)).quadrances 2 := by
  rewrite [targetBank_child_quadrances, targetBank_child_quadrances]
  rfl

/-- The two sides of an original-vertex-to-center spoke use the same saved insertion quadrance. -/
theorem targetBank_vertex_spoke {gluing : Gluing source} (incidence : OccurrenceIncidence gluing)
    (bank : FaceBank source sourceInputs) (locals : DependentVector (fun index => Local bank index))
    (corner : Corner source) :
    ((targetBank incidence bank locals).get (child corner 1)).quadrances 1 =
      ((targetBank incidence bank locals).get (child corner.next 0)).quadrances 2 := by
  rewrite [targetBank_child_quadrances, targetBank_child_quadrances]
  change (locals.get corner.face).insertion.radialQuadrances corner.position =
    (locals.get corner.face).insertion.radialQuadrances
      (Corner.previousPosition (Corner.nextPosition corner.position))
  rewrite [Corner.previous_next_position]
  rfl

/-- Either target half of an original occurrence scales its original cached edge quadrance. -/
theorem targetBank_half {gluing : Gluing source} (incidence : OccurrenceIncidence gluing)
    (bank : FaceBank source sourceInputs) (locals : DependentVector (fun index => Local bank index))
    (corner : Corner source) (side : Fin 2) :
    ((targetBank incidence bank locals).get (child corner side)).quadrances 0 =
      (if side.val = 0 then (1 / 2 : Rational) else 1 - 1 / 2) ^ 2 *
        (bank.get corner.face).quadrances corner.position := by
  rewrite [targetBank_child_quadrances]
  have cases : side = 0 ∨ side = 1 := (by decide : ∀ side : Fin 2, side = 0 ∨ side = 1) side
  rcases cases with first | second
  · cases first
    exact (locals.get corner.face).split_half_quadrance corner.position 0
  · cases second
    exact (locals.get corner.face).split_half_quadrance corner.position 1

/-- Both occurrences of either original internal half agree in the actual target incidence. -/
theorem targetBank_half_matched {gluing : Gluing source} (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence sourceInputs)
    (locals : DependentVector (fun index => Local original.bank index))
    (index : Fin source.internalEdges.length) (half : Bool) :
    MatchedEdge (targetIncidence incidence) (targetBank incidence original.bank locals)
      (Fin.cast (internalEdges_length incidence).symm (Fin.castAdd (childCount source)
        (Fin.mkDivMod index (boolIndex half)))) := by
  unfold MatchedEdge Realization.edgeQuadrance
  rewrite [← targetRawSlot_interior incidence index false half,
    ← targetRawSlot_interior incidence index true half, targetCorner_rawSlot, targetCorner_rawSlot]
  have matched := original.matched index
  unfold MatchedEdge Realization.edgeQuadrance at matched
  have complementary : (1 : Rational) - 1 / 2 = 1 / 2 := by decide
  cases half
  · change ((targetBank incidence original.bank locals).get
      (child (incidence.corner (.interior index false)) 0)).quadrances 0 =
      ((targetBank incidence original.bank locals).get (child (incidence.corner (.interior index true)) 1)).quadrances 0
    rewrite [targetBank_half, targetBank_half, complementary, matched]
    rfl
  · change ((targetBank incidence original.bank locals).get
      (child (incidence.corner (.interior index false)) 1)).quadrances 0 =
      ((targetBank incidence original.bank locals).get (child (incidence.corner (.interior index true)) 0)).quadrances 0
    rewrite [targetBank_half, targetBank_half, complementary, matched]
    rfl

/-- Both actual target occurrences of each original corner spoke use the same saved local cache. -/
theorem targetBank_spoke_matched {gluing : Gluing source} (incidence : OccurrenceIncidence gluing)
    (bank : FaceBank source sourceInputs) (locals : DependentVector (fun index => Local bank index))
    (corner : Corner source) (midpointSpoke : Bool) :
    MatchedEdge (targetIncidence incidence) (targetBank incidence bank locals)
      (Fin.cast (internalEdges_length incidence).symm
        (Fin.natAdd (source.internalEdges.length * 2) (child corner (boolIndex midpointSpoke)))) := by
  unfold MatchedEdge Realization.edgeQuadrance
  rewrite [← targetRawSlot_spoke incidence corner midpointSpoke false,
    ← targetRawSlot_spoke incidence corner midpointSpoke true, targetCorner_rawSlot, targetCorner_rawSlot]
  cases midpointSpoke
  · change ((targetBank incidence bank locals).get (child corner.previous 1)).quadrances 1 =
      ((targetBank incidence bank locals).get (child corner 0)).quadrances 2
    have result := targetBank_vertex_spoke incidence bank locals corner.previous
    rewrite [Corner.next_previous] at result
    exact result
  · change ((targetBank incidence bank locals).get (child corner 0)).quadrances 1 =
      ((targetBank incidence bank locals).get (child corner 1)).quadrances 2
    exact targetBank_midpoint_spoke incidence bank locals corner

/-- Every actual target internal edge matches using its original half or saved spoke cache. -/
theorem targetBank_matched {gluing : Gluing source} (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence sourceInputs)
    (locals : DependentVector (fun index => Local original.bank index))
    (index : Fin (triangulation incidence).internalEdges.length) :
    MatchedEdge (targetIncidence incidence) (targetBank incidence original.bank locals) index := by
  let coded := Fin.cast (internalEdges_length incidence) index
  have index_eq : index = Fin.cast (internalEdges_length incidence).symm coded := by
    apply Fin.ext
    rfl
  rewrite [index_eq]
  rcases Purelib.Data.Fin.addCases_split coded with ⟨half, half_eq⟩ | ⟨spoke, spoke_eq⟩
  · rewrite [half_eq]
    have result := targetBank_half_matched incidence original locals
      (Purelib.Data.Fin.divNat half) (Purelib.Topology.Surface.Triangulation.OccurrenceRefinement.indexBool
        (Purelib.Data.Fin.modNat half))
    rewrite [Purelib.Topology.Surface.Triangulation.OccurrenceRefinement.boolIndex_indexBool,
      Purelib.Data.Fin.mkDivMod_divNat_modNat] at result
    exact result
  · rewrite [spoke_eq]
    have result := targetBank_spoke_matched incidence original.bank locals (parentCorner spoke)
      (Purelib.Topology.Surface.Triangulation.OccurrenceRefinement.indexBool (childSide spoke))
    rewrite [Purelib.Topology.Surface.Triangulation.OccurrenceRefinement.boolIndex_indexBool,
      Purelib.Topology.Surface.Triangulation.OccurrenceRefinement.child_parentCorner] at result
    exact result

/-- Split an actual insertion child along its original edge at the retained midpoint.

The split is indexed by the same successor-sized original face bank required
by the local edge-splitting construction, and retains the insertion caches.
-/
@[expose] def split (bank : FaceBank source sourceInputs) (index : Fin (remaining + 1))
    (position : Fin 3) :
    Face.EdgeSplit (insertedFace bank index position) 0 (midpoint (sourceInputs index) position) :=
  Face.EdgeSplit.ofSegment (insertedFace bank index position) 0 (midpoint (sourceInputs index) position)

/-- Both retained half-edge quadrances scale the same original edge cache. -/
theorem split_half_quadrance (bank : FaceBank source sourceInputs) (index : Fin (remaining + 1))
    (position : Fin 3) (half : Fin 2) :
    (split bank index position).halfQuadrances half =
      (if half.val = 0 then (1 / 2 : Rational) else 1 - 1 / 2) ^ 2 *
        (bank.get index).quadrances position := by
  rewrite [(split bank index position).half_eq, insertedFace_original_quadrance]
  rfl

end Nonempty

/-- Retained local subdivisions for every original face, including the empty family. -/
@[expose] def Locals : {faceCount : Nat} → {owner : Stokes.Triangulation vertexCount faceCount} →
    {inputs : VectorData FaceData faceCount} → FaceBank owner inputs → Type 2
  | 0, _, _, _ => PUnit
  | _ + 1, _, _, bank => DependentVector (fun index => Local bank index)

/-- Build the local subdivision family without choosing an original face in the empty case. -/
@[expose] def locals : {faceCount : Nat} → {owner : Stokes.Triangulation vertexCount faceCount} →
    {inputs : VectorData FaceData faceCount} → (bank : FaceBank owner inputs) → Locals bank
  | 0, _, _, _ => PUnit.unit
  | _ + 1, _, _, bank => Local.bank bank

/-- Assemble the target bank from the same retained local family, including an empty source domain. -/
@[expose] def bank : {faceCount : Nat} → {owner : Stokes.Triangulation vertexCount faceCount} →
    {gluing : Gluing owner} → {inputs : VectorData FaceData faceCount} →
    (incidence : OccurrenceIncidence gluing) → (original : FaceBank owner inputs) → Locals original →
    FaceBank (triangulation incidence) (targetInputs owner inputs)
  | 0, _, _, _, _, _, _ => FaceBank.ofFaces (fun index => Fin.elim0 index)
  | _ + 1, _, _, _, incidence, original, saved => targetBank incidence original saved

/-- Refine the original matching using the same retained local subdivisions.

The target matching covers every actual occurrence slot. Empty source faces
are handled by the target incidence, which excludes any internal target slot.
-/
@[expose] def matching : {faceCount : Nat} → {owner : Stokes.Triangulation vertexCount faceCount} →
    {gluing : Gluing owner} → {inputs : VectorData FaceData faceCount} →
    (incidence : OccurrenceIncidence gluing) → (original : Matching incidence inputs) →
    (saved : Locals original.bank) → Matching (targetIncidence incidence) (targetInputs owner inputs)
  | 0, _, _, _, incidence, original, saved =>
      ⟨bank incidence original.bank saved, fun index =>
        Fin.elim0 (((targetIncidence incidence).corner (.interior index false)).face)⟩
  | _ + 1, _, _, _, incidence, original, saved =>
      ⟨targetBank incidence original.bank saved, targetBank_matched incidence original saved⟩

end Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

end
