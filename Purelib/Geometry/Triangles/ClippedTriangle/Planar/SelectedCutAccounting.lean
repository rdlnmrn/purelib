module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ZeroFaceBoundary
-- The original seam and loop bank bodies are private in their owner.
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SelectedBoundary
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Tactic.Ring

/-! # Selected original supported-cut accounting

The selected face occurrences are decomposed into the original boundary,
exposed seam and collapsed loop banks, retaining each occurrence's index.
-/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Topology.Mesh
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- Selected sides of one seam have the same supported-cut sum as its exposed sides.

Both selected occurrences cancel as a reversed pair; a single selected
occurrence retains its original direction and index.
-/
theorem selectedSeamSides_supportedScalarCut {faces : List CoordinateTriangle}
    (box : Box) (boundary : Fin 4) (cut : Rational)
    (selected : List (CoordinateTriangle × Nat)) (seam : IndexedSeamPair faces) :
    supportedScalarCutSum box boundary cut (selectedSeamSides selected seam) =
      supportedScalarCutSum box boundary cut (exposedSeamSides selected seam) := by
  cases disposition : seamDisposition selected seam with
  | both =>
    rw [selectedSeamSides, exposedSeamSides, disposition]
    change supportedScalarCut box boundary cut seam.reverseSide +
      (supportedScalarCut box boundary cut seam.forwardSide + 0) = 0
    have cancel := supportedScalarCut_seam box boundary cut seam
    calc
      _ = supportedScalarCut box boundary cut seam.reverseSide +
        supportedScalarCut box boundary cut seam.forwardSide := by ring1
      _ = 0 := cancel
  | forwardOnly => rw [selectedSeamSides, exposedSeamSides, disposition]
  | reverseOnly => rw [selectedSeamSides, exposedSeamSides, disposition]
  | neither => rw [selectedSeamSides, exposedSeamSides, disposition]

/-- The original seam bank has the same supported-cut sum as its exposed bank. -/
private theorem seamBank_supportedScalarCut {faces : List CoordinateTriangle}
    (box : Box) (boundary : Fin 4) (cut : Rational)
    (selected : List (CoordinateTriangle × Nat)) (seams : List (IndexedSeamPair faces)) :
    supportedScalarCutSum box boundary cut (seams.flatMap (selectedSeamSides selected)) =
      supportedScalarCutSum box boundary cut (seams.flatMap (exposedSeamSides selected)) := by
  induction seams with
  | nil => rfl
  | cons seam rest ih =>
    change supportedScalarCutSum box boundary cut (selectedSeamSides selected seam ++
      rest.flatMap (selectedSeamSides selected)) =
      supportedScalarCutSum box boundary cut (exposedSeamSides selected seam ++
        rest.flatMap (exposedSeamSides selected))
    rw [supportedScalarCutSum_append, supportedScalarCutSum_append,
      selectedSeamSides_supportedScalarCut, ih]

/-- The selected original loop bank contributes zero supported cut. -/
private theorem loopBank_supportedScalarCut {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (boundary : Fin 4) (cut : Rational) :
    supportedScalarCutSum box boundary cut work.loopSides = 0 := by
  have loops : ∀ side ∈ work.loopSides, supportedScalarCut box boundary cut side = 0 := by
    intro side member
    unfold FilteredIncidence.loopSides at member
    have source := (Filter.mem_filter.mp member).1
    obtain ⟨loop, _, same⟩ := Map.mem_map.mp source
    cases same
    apply supportedScalarCut_of_collapsed
    exact (congrArg Prod.fst loop.coordinates).trans (congrArg Prod.snd loop.coordinates).symm
  generalize h : work.loopSides = sides at loops ⊢
  clear h
  induction sides with
  | nil => rfl
  | cons side rest ih =>
    have same := loops side (List.Mem.head rest)
    have tail := ih (fun item member => loops item (List.Mem.tail side member))
    change supportedScalarCut box boundary cut side + supportedScalarCutSum box boundary cut rest = 0
    rw [same, tail]
    ring1

/-- Selected face sides have the supported-cut sum of the boundary and exposed sides.

The same filtered incidence supplies all banks. Both-selected reversed seams
and original loops cancel, while each one-selected seam remains exposed.
-/
theorem FilteredIncidence.faceSides_supportedScalarCut {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (boundary : Fin 4) (cut : Rational) :
    supportedScalarCutSum box boundary cut work.faceSides =
      supportedScalarCutSum box boundary cut (work.boundarySides ++ work.exposedSides) := by
  rw [supportedScalarCutSum_perm box boundary cut work.faceSides_perm_incidenceSides,
    work.incidenceSides_eq, work.internalSides_eq, supportedScalarCutSum_append,
    supportedScalarCutSum_append, loopBank_supportedScalarCut,
    supportedScalarCutSum_append]
  change _ + (supportedScalarCutSum box boundary cut
    (work.indexed.val.1.flatMap (selectedSeamSides work.selected.val)) + 0) =
    _ + supportedScalarCutSum box boundary cut
      (work.indexed.val.1.flatMap (exposedSeamSides work.selected.val))
  rw [seamBank_supportedScalarCut]
  ring1

/-- Both selected sides of the same indexed seam contribute zero to area and any supported cut. -/
private theorem selectedSeamSides_both_readback {faces : List CoordinateTriangle}
    (box : Box) (side : Fin 4) (cut : Rational) (selected : List (CoordinateTriangle × Nat))
    (seam : IndexedSeamPair faces) (sealed : seamDisposition selected seam = .both) :
    CoordinateBoundary.edgeSum (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices faces))
        ((selectedSeamSides selected seam).map (edge cornerIndex)) = 0 ∧
      supportedScalarCutSum box side cut (selectedSeamSides selected seam) = 0 := by
  refine ⟨selectedSeamSides_both_zero selected seam sealed, ?_⟩
  have scalar := selectedSeamSides_supportedScalarCut box side cut selected seam
  rw [exposedSeamSides, sealed] at scalar
  exact scalar

/-- A sealed descendant of an original indexed seam has zero area and supported crossing.

The child is read at its original occurrence in the actual retained pair
transport of the two original sides. The selected leaves are tested at
their transported indices, and the coordinate and scalar folds consume
those same reversed occurrences.
-/
theorem transported_seam_sealed {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) (original : IndexedSeamPair faces)
    (retained : {value : work.PairStep original.pair // value = work.transportEdgePair original.pair})
    (index : Fin (original.transportRetained work retained).1.length)
    (selected : List (CoordinateTriangle × Nat)) (box : Box) (boundary : Fin 4) (cut : Rational)
    (sealed : seamDisposition selected ((original.transportRetained work retained).1.get index) = .both) :
    let seam := (original.transportRetained work retained).1.get index
    CoordinateBoundary.edgeSum
      (CoordinateTriangulation.vertexAt (CoordinateTriangulation.triangleVertices work.leaves))
      ((selectedSeamSides selected seam).map (edge cornerIndex)) = 0 ∧
      supportedScalarCutSum box boundary cut (selectedSeamSides selected seam) = 0 :=
  selectedSeamSides_both_readback box boundary cut selected _ sealed

end Purelib.Geometry.Triangles.ClippedTriangle.Planar
