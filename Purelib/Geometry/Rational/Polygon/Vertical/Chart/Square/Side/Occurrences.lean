module

public import Purelib.Geometry.Rational.Polygon.Vertical.Chart.Square.Incidence
public import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Data.List.Cartesian
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic

/-! # Original square-side occurrence partition into exterior sides and paired seams -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Topology.Surface.Triangulation

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}

/-- The twelve local side positions in original chart-cell and directed-clock order. -/
private def localSides : List (Fin 3 × Fin 4) :=
  Cartesian.productList (List.ofFn fun vertex => vertex) (List.ofFn fun side => side)

/-- One native face's occurrence labels in the original mesh. -/
private def faceSides (triangles : Triangles saved) (face : Fin triangles.faces.length) : List (SquareSide triangles) :=
  localSides.map (fun position => SquareSide.ofCorner ⟨face, position.1⟩ position.2)

/-- The original outgoing triangle edge retains its two successive halves. -/
private def edgeHalves (corner : Corner triangles.mesh.triangulation) : List (SquareSide triangles) :=
  [SquareSide.firstHalf corner, SquareSide.lastHalf corner]

/-- The three same-face radial seams match a square right side with the next original square's top side. -/
private def faceRadialPairs (triangles : Triangles saved) (face : Fin triangles.faces.length) :
    List (SquareSide triangles × SquareSide triangles) :=
  List.ofFn fun position : Fin 3 =>
    let corner : Corner triangles.mesh.triangulation := ⟨face, position⟩
    (SquareSide.ofCorner corner 1, SquareSide.ofCorner corner.next 2)

/-- The two half-side pairs of the same original signed triangle seam. -/
private def edgeHalfPairs (first last : Corner triangles.mesh.triangulation) :
    List (SquareSide triangles × SquareSide triangles) :=
  [(SquareSide.firstHalf first, SquareSide.lastHalf last), (SquareSide.lastHalf first, SquareSide.firstHalf last)]

/-- The exact once-oriented seam pairs of the original square cover in face and original edge order. -/
def squareSeamPairs (surface : triangles.Surface) : List (SquareSide triangles × SquareSide triangles) :=
  ((List.ofFn fun face : Fin triangles.faces.length => face).flatMap (faceRadialPairs triangles)) ++
    surface.manifold.incidence.internalCornerPairs.flatMap (fun pair => edgeHalfPairs pair.1 pair.2)

/-- The finite local reorder retains both original halves and both radial directions once. -/
private theorem localReordering :
    List.Perm localSides
      ((List.ofFn fun vertex : Fin 3 => [(vertex, (0 : Fin 4)), (Corner.nextPosition vertex, 3)]).flatten ++
        (List.ofFn fun vertex : Fin 3 => [(vertex, (1 : Fin 4)), (Corner.nextPosition vertex, 2)]).flatten) := by
  let original : List (Fin 12) := List.ofFn fun index => index
  let ordered : List (Fin 12) := [0, 7, 4, 11, 8, 3, 1, 6, 5, 10, 9, 2]
  let side (index : Fin 12) : Fin 3 × Fin 4 :=
    (⟨index.val / 4 % 3, Nat.mod_lt _ (by decide +kernel)⟩, ⟨index.val % 4, Nat.mod_lt _ (by decide +kernel)⟩)
  change List.Perm (original.map side) (ordered.map side)
  apply Permutation.map side
  have first : original.Nodup := by decide +kernel
  have last : ordered.Nodup := by decide +kernel
  have slots : ∀ index : Fin 12, index ∈ original ↔ index ∈ ordered := by
    refine @of_decide_eq_true _ (@Nat.decidableForallFin 12 _ (fun index => by
      let : Decidable (index ∈ original) := @Membership.decideEq _ (instDecidableEqFin 12) index original
      let : Decidable (index ∈ ordered) := @Membership.decideEq _ (instDecidableEqFin 12) index ordered
      infer_instance)) ?_
    decide +kernel
  exact Permutation.of_nodup_mem_iff first last slots

/-- Writing the original square sides in original face blocks retains their exact original order. -/
private theorem squareSides_faceBlocks (triangles : Triangles saved) :
    squareSides triangles =
      (List.ofFn fun face : Fin triangles.faces.length => face).flatMap (faceSides triangles) := by
  unfold squareSides squareCells
  rw [Flatten.flatMap_assoc_direct]
  apply Flatten.flatMap_congr_direct
  intro face _
  rfl

/-- The local checked reorder supplies the original triangle occurrence rule without losing a square side. -/
private theorem faceSides_permutation (triangles : Triangles saved) (face : Fin triangles.faces.length) :
    List.Perm (faceSides triangles face)
      ((List.ofFn fun position : Fin 3 =>
        edgeHalves (⟨face, position⟩ : Corner triangles.mesh.triangulation)).flatten ++
        ([] ++ (faceRadialPairs triangles face).flatMap (fun pair => [pair.1, pair.2]))) := by
  exact Permutation.map (fun position => SquareSide.ofCorner (⟨face, position.1⟩ : Corner _) position.2)
    localReordering

/-- The already retained component order is exactly a reorder of the original square boundary halves. -/
private theorem squareExterior_permutation (surface : triangles.Surface) :
    List.Perm ((List.ofFn fun index : Fin triangles.mesh.triangulation.boundary.length => index).flatMap
      surface.squareExteriorAt) surface.squareExterior.flatten := by
  unfold squareExterior
  rw [← Flatten.flatMap_eq, ← Flatten.flatMap_assoc_direct]
  exact Permutation.flatMap surface.squareExteriorAt surface.boundary.inventory_permutation.symm

/-- The same two opposing original edge halves permute into their two matched square pairs. -/
private theorem halfPairs_permutation (first last : Corner triangles.mesh.triangulation) :
    List.Perm (edgeHalves first ++ edgeHalves last)
      ((edgeHalfPairs first last).flatMap (fun pair => [pair.1, pair.2])) := by
  change List.Perm
    [SquareSide.firstHalf first, SquareSide.lastHalf first, SquareSide.firstHalf last, SquareSide.lastHalf last]
    [SquareSide.firstHalf first, SquareSide.lastHalf last, SquareSide.lastHalf first, SquareSide.firstHalf last]
  apply List.Perm.cons
  exact (List.Perm.cons _ (List.Perm.swap _ _ [])).trans (List.Perm.swap _ _ _)

/-- The same generated square observations group once into the exact exterior and actual paired seams.

The native cell inventory remains on the left. The right groups each
original exterior component in its original cycle order and both
directions of each actual mate, without identifying distinct occurrences.
-/
theorem squareSide_occurrence_permutation (surface : triangles.Surface) :
    List.Perm (squareSides triangles)
      (surface.squareExterior.flatten ++ surface.squareSeamPairs.flatMap (fun pair => [pair.1, pair.2])) := by
  let owner := triangles.mesh.triangulation
  let incidence := surface.manifold.incidence
  let sides (face : Fin triangles.faces.length) := faceSides triangles face
  let radial := (List.ofFn fun face : Fin triangles.faces.length => face).flatMap (faceRadialPairs triangles)
  let orderedBoundary := (List.ofFn fun index : Fin owner.boundary.length => index).flatMap surface.squareExteriorAt
  let edgePair (pair : Corner owner × Corner owner) := edgeHalfPairs pair.1 pair.2
  let internal := incidence.internalCornerPairs.flatMap edgePair
  let expand (pair : SquareSide triangles × SquareSide triangles) := [pair.1, pair.2]
  have original := incidence.refine_occurrences sides edgeHalves (fun _ => []) (faceRadialPairs triangles)
    (faceSides_permutation triangles)
  rw [squareSides_faceBlocks]
  have noCollapsed (faces : List (Fin triangles.faces.length)) :
      (faces.flatMap fun _ => ([] : List (SquareSide triangles))) = [] := by
    induction faces with
    | nil => rfl
    | cons _ _ retained => exact retained
  rw [noCollapsed, List.append_nil] at original
  refine original.trans ?_
  have boundaryEq :
      (Slot.boundaryOccurrences owner).flatMap (fun slot => edgeHalves (incidence.corner slot)) = orderedBoundary := by
    unfold Slot.boundaryOccurrences orderedBoundary
    have mapBoundary :
        (List.ofFn (fun i : Fin owner.boundary.length => i)).map (fun i => (Slot.boundary i : Slot owner)) =
          List.ofFn (fun index : Fin owner.boundary.length => (Slot.boundary index : Slot owner)) :=
      OfFn.Basic.map_ofFn
    rw [← mapBoundary, Flatten.flatMap_map]
    rfl
  rw [boundaryEq]
  have internalOrder :
      List.Perm ((Slot.internalPairs owner).flatMap (fun pair =>
        edgeHalves (incidence.corner pair.1) ++ edgeHalves (incidence.corner pair.2)))
        (internal.flatMap expand) := by
    have mapPairs :
        (Slot.internalPairs owner).map (fun pair => (incidence.corner pair.1, incidence.corner pair.2)) =
          incidence.internalCornerPairs := by
      unfold Slot.internalPairs
      rw [OfFn.Basic.map_ofFn, incidence.internalCornerPairs_original]
      rfl
    unfold internal
    rw [Flatten.flatMap_assoc_direct, ← mapPairs, Flatten.flatMap_map]
    have group : ∀ entries : List (Slot owner × Slot owner),
        List.Perm (entries.flatMap (fun pair =>
          edgeHalves (incidence.corner pair.1) ++ edgeHalves (incidence.corner pair.2)))
          (entries.flatMap (fun pair =>
            (edgePair (incidence.corner pair.1, incidence.corner pair.2)).flatMap expand)) := by
      intro entries
      induction entries with
      | nil => exact .nil
      | cons pair remaining retained =>
        exact (Permutation.append_right _ (halfPairs_permutation (incidence.corner pair.1)
          (incidence.corner pair.2))).trans (Permutation.append_left _ retained)
    exact group _
  have one := Permutation.append_left (orderedBoundary ++ radial.flatMap expand) internalOrder
  have two := Permutation.append_right (internal.flatMap expand)
    (Permutation.append_right (radial.flatMap expand) (squareExterior_permutation surface))
  refine one.trans (two.trans ?_)
  unfold squareSeamPairs
  rw [Flatten.flatMap_append, List.append_assoc]

/-- Every retained seam pair reads its same actual opposed square mate. -/
theorem squareSeamPairs_mate (surface : triangles.Surface) (pair : SquareSide triangles × SquareSide triangles)
    (member : pair ∈ surface.squareSeamPairs) : surface.squareMate pair.1 = some pair.2 := by
  let incidence := surface.manifold.incidence
  unfold squareSeamPairs at member
  rcases Membership.mem_append.mp member with withinFace | betweenFaces
  · obtain ⟨face, _, belongs⟩ := Flatten.mem_flatMap.mp withinFace
    unfold faceRadialPairs at belongs
    obtain ⟨position, read⟩ := OfFn.Basic.mem_ofFn.mp belongs
    rw [← read]
    exact surface.squareMate_right (⟨face, position⟩ : Corner triangles.mesh.triangulation)
  · obtain ⟨original, belongs, chosen⟩ := Flatten.mem_flatMap.mp betweenFaces
    let slot := incidence.internalCornerPairIndex original belongs
    have paired : incidence.mate original.1 = some original.2 := by
      rw [← slot.property]
      exact incidence.mate_internal_corner slot.val false
    change pair ∈ [(SquareSide.firstHalf original.1, SquareSide.lastHalf original.2),
      (SquareSide.lastHalf original.1, SquareSide.firstHalf original.2)] at chosen
    rcases Membership.mem_cons.mp chosen with rfl | chosen
    · rw [squareMate_firstHalf, paired]
      rfl
    · rcases Membership.mem_cons.mp chosen with rfl | impossible
      · rw [squareMate_lastHalf, paired]
        rfl
      · cases impossible

end Purelib.Geometry.Rational.Polygon.Vertical.Triangles.Surface

end
