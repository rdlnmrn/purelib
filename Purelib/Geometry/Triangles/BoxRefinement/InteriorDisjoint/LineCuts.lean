module

public import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint
-- The retained cut recursion reduces the original owner's unexposed leaves.
import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.Insertion
import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.Edge
import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.Flip

/-! # Strict interiors through retained line cuts -/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)

/-- Transport uniqueness along an equality of ordered face lists. -/
private theorem unique_of_equal {firstFaces lastFaces : List CoordinateTriangle}
    {firstOriginal lastOriginal : CoordinateTriangle} (equal : firstFaces = lastFaces)
    (first : Refinement firstOriginal firstFaces) (last : Refinement lastOriginal lastFaces)
    (unique : first.StrictInteriorUnique) : last.StrictInteriorUnique := by
  cases equal
  exact unique

/-- Splicing an ordered local refinement preserves strict-interior uniqueness.

The retained prefix and suffix preserve occurrence identities, even for
repeated faces and degenerate children.
-/
theorem Refinement.splice_strictInteriorUnique {original parent : CoordinateTriangle}
    {localFaces : List CoordinateTriangle} (inner : Refinement parent localFaces)
    (before after : List CoordinateTriangle)
    (previous : Refinement original (before ++ parent :: after))
    (unique : previous.StrictInteriorUnique) :
    (inner.splice before after previous).StrictInteriorUnique := by
  induction inner generalizing before after with
  | original =>
      apply unique_of_equal ?_ previous _ unique
      simp only [-eq_self, -iff_self, List.append_assoc, List.cons_append, List.nil_append]
      rfl
  | insert front back face inserted position previousLocal ih =>
      have retained : Refinement original ((before ++ front) ++ face :: (back ++ after)) := by
        simpa only [-eq_self, -iff_self, List.append_assoc, List.cons_append] using
          previousLocal.splice before after previous
      have retainedUnique : retained.StrictInteriorUnique := by
        apply unique_of_equal ?_ (previousLocal.splice before after previous) retained
          (ih before after previous unique)
        simp only [-eq_self, -iff_self, List.append_assoc, List.cons_append]
        rfl
      cases position with
      | interior value reading =>
          have next := Refinement.insert_interior_strictInteriorUnique (before ++ front) (back ++ after)
            face inserted value reading retained retainedUnique
          apply unique_of_equal ?_ _ _ next
          simp only [-eq_self, -iff_self, List.append_assoc]
          rfl
      | firstSecond time lower upper reading =>
          have next := Refinement.insert_firstSecond_strictInteriorUnique (before ++ front) (back ++ after)
            face inserted time lower upper reading retained retainedUnique
          apply unique_of_equal ?_ _ _ next
          simp only [-eq_self, -iff_self, List.append_assoc]
          rfl
      | secondThird time lower upper reading =>
          have next := Refinement.insert_secondThird_strictInteriorUnique (before ++ front) (back ++ after)
            face inserted time lower upper reading retained retainedUnique
          apply unique_of_equal ?_ _ _ next
          simp only [-eq_self, -iff_self, List.append_assoc]
          rfl
      | thirdFirst time lower upper reading =>
          have next := Refinement.insert_thirdFirst_strictInteriorUnique (before ++ front) (back ++ after)
            face inserted time lower upper reading retained retainedUnique
          apply unique_of_equal ?_ _ _ next
          simp only [-eq_self, -iff_self, List.append_assoc]
          rfl
  | cyclic front back a b c old new first second previousLocal ih =>
      have retained : Refinement original ((before ++ front) ++ old :: (back ++ after)) := by
        simpa only [-eq_self, -iff_self, List.append_assoc, List.cons_append] using
          previousLocal.splice before after previous
      have retainedUnique : retained.StrictInteriorUnique := by
        apply unique_of_equal ?_ (previousLocal.splice before after previous) retained
          (ih before after previous unique)
        simp only [-eq_self, -iff_self, List.append_assoc, List.cons_append]
        rfl
      have next := Refinement.cyclic_strictInteriorUnique (before ++ front) (back ++ after)
        a b c old new first second retained retainedUnique
      apply unique_of_equal ?_ _ _ next
      simp only [-eq_self, -iff_self, List.append_assoc, List.cons_append]
      rfl
  | flip front between back left right newLeft newRight step previousLocal ih =>
      rcases step with ⟨a, b, c, d, first, second, newFirst, newSecond, crossing⟩
      have retained : Refinement original
          ((before ++ front) ++ left :: (between ++ right :: (back ++ after))) := by
        simpa only [-eq_self, -iff_self, List.append_assoc, List.cons_append] using
          previousLocal.splice before after previous
      have retainedUnique : retained.StrictInteriorUnique := by
        apply unique_of_equal ?_ (previousLocal.splice before after previous) retained
          (ih before after previous unique)
        simp only [-eq_self, -iff_self, List.append_assoc, List.cons_append]
        rfl
      have next := Refinement.flip_strictInteriorUnique (before ++ front) between (back ++ after)
        a b c d left right newLeft newRight first second newFirst newSecond crossing retained retainedUnique
      apply unique_of_equal ?_ _ _ next
      simp only [-eq_self, -iff_self, List.append_assoc, List.cons_append]
      rfl

/-- Replaying the retained cuts preserves uniqueness of the surrounding refinement.

Each step uses the stored local refinement at its original occurrence, then
continues through the same cached tail and its resulting ordered leaves.
-/
theorem LineCuts.refine_strictInteriorUnique {first last : Canonical} {faces : List CoordinateTriangle}
    (work : LineCuts first last faces) {original : CoordinateTriangle}
    (before after : List CoordinateTriangle)
    (previous : Refinement original (before ++ faces ++ after))
    (unique : previous.StrictInteriorUnique) :
    (work.refine before after previous).StrictInteriorUnique := by
  induction work generalizing before after with
  | nil =>
      apply unique_of_equal ?_ previous _ unique
      rfl
  | @cons face rest cut localWork tail ih =>
      have selected : Refinement original (before ++ face :: (rest ++ after)) := by
        simpa only [-eq_self, -iff_self, List.append_assoc, List.cons_append] using previous
      have selectedUnique : selected.StrictInteriorUnique := by
        apply unique_of_equal ?_ previous selected unique
        simp only [-eq_self, -iff_self, List.append_assoc, List.cons_append]
        rfl
      have inserted := localWork.val.2.splice before (rest ++ after) selected
      have insertedUnique := localWork.val.2.splice_strictInteriorUnique before (rest ++ after) selected selectedUnique
      have retained : Refinement original ((before ++ localWork.val.1) ++ rest ++ after) := by
        simpa only [-eq_self, -iff_self, List.append_assoc] using inserted
      have retainedUnique : retained.StrictInteriorUnique := by
        apply unique_of_equal ?_ inserted retained insertedUnique
        simp only [-eq_self, -iff_self, List.append_assoc]
        rfl
      have following := ih (before ++ localWork.val.1) after retained retainedUnique
      apply unique_of_equal ?_ _ _ following
      simp only [-eq_self, -iff_self, LineCuts.leaves, List.append_assoc]
      rfl

/-- A retained sequence of line cuts preserves strict-interior uniqueness.

Each stage consumes the exact refinement produced by the preceding stage,
including repeated or degenerate face occurrences.
-/
theorem LineSequence.refine_strictInteriorUnique {lines : List (Canonical × Canonical)}
    {faces : List CoordinateTriangle} (work : LineSequence lines faces)
    {original : CoordinateTriangle} (before after : List CoordinateTriangle)
    (previous : Refinement original (before ++ faces ++ after))
    (unique : previous.StrictInteriorUnique) :
    (work.refine before after previous).StrictInteriorUnique := by
  induction work generalizing before after with
  | nil => exact unique
  | cons first tail ih =>
      exact ih before after (first.refine before after previous)
        (first.refine_strictInteriorUnique before after previous unique)

/-- The actual four box-line cuts from the original occurrence have unique strict interiors. -/
theorem boxLineSequence_strictInteriorUnique (box : Box) (triangle : CoordinateTriangle) :
    ((boxLineSequence box triangle).refine [] [] .original).StrictInteriorUnique :=
  (boxLineSequence box triangle).refine_strictInteriorUnique [] [] .original
    (Refinement.original_strictInteriorUnique triangle)

end Purelib.Geometry.Triangles.BoxRefinement
