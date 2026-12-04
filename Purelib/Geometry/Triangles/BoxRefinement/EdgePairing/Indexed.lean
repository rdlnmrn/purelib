module

public import Purelib.Geometry.Triangles.BoxRefinement.EdgePairing
import Purelib.Data.List.GetD
import Purelib.Data.List.Prefix.Take
import Purelib.Tactic.QuotientFreeOmega

/-! # Ordered coordinate pair readbacks from original indexed triangle sides -/

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {faces : List CoordinateTriangle}

/-- At its original occurrence, an indexed triangle side reads the same cyclic face as its coordinates. -/
private theorem IndexedSide.cycle (side : IndexedSide faces) :
    let face := faces.get side.val.source
    let ends := sourceCoordinates faces side.val
    CyclicFace face ends.1 ends.2 (coordinateOpposite face side.val.first) := by
  rw [side.coordinates]
  exact CyclicFace.coordinateSide _ _

/-- Recover the original two ordered list splits without searching any coordinate values. -/
private def orderedPair (earlier later : IndexedSide faces)
    (ordered : earlier.val.source.val < later.val.source.val)
    (reversed : sourceCoordinates faces earlier.val = (sourceCoordinates faces later.val).swap) :
    let ends := sourceCoordinates faces later.val
    {pair : EdgePair ends.1 ends.2 faces //
      pair.left.faceIndex = earlier.val.source ∧ pair.rightFaceIndex = later.val.source} := by
  let start := earlier.val.source.val
  let finish := later.val.source.val
  let ends := sourceCoordinates faces later.val
  let earlierFace := faces.get earlier.val.source
  let laterFace := faces.get later.val.source
  have during : start + 1 ≤ finish := ordered
  have finalBound : finish < faces.length := later.val.source.isLt
  have earlierCycle : CyclicFace earlierFace ends.2 ends.1
      (coordinateOpposite earlierFace earlier.val.first) := by
    have reading := earlier.cycle
    dsimp only at reading
    rw [reversed] at reading
    exact reading
  let left : EdgeLocation ends.2 ends.1 faces :=
    ⟨faces.take start, earlierFace, faces.drop (start + 1),
      (Prefix.Take.take_getElem_drop faces start earlier.val.source.isLt).symm,
      coordinateOpposite earlierFace earlier.val.first, earlierCycle⟩
  let offset := finish - (start + 1)
  have offsetEq : (start + 1) + offset = finish := by omega0
  have offsetBound : offset < left.after.length := by
    change offset < (faces.drop (start + 1)).length
    rw [Prefix.Take.length_drop]
    omega0
  have offsetRead : left.after[offset]'offsetBound = laterFace :=
    (getElem_drop faces (start + 1) offset offsetBound (offsetEq ▸ finalBound)).trans
      (getElem_congr rfl offsetEq _)
  have laterCycle : CyclicFace (left.after[offset]'offsetBound) ends.1 ends.2
      (coordinateOpposite laterFace later.val.first) := by
    rw [offsetRead]
    exact later.cycle
  let right : EdgeLocation ends.1 ends.2 left.after :=
    ⟨left.after.take offset, left.after[offset]'offsetBound, left.after.drop (offset + 1),
      (Prefix.Take.take_getElem_drop left.after offset offsetBound).symm,
      coordinateOpposite laterFace later.val.first, laterCycle⟩
  let pair : EdgePair ends.1 ends.2 faces := ⟨left, right⟩
  have leftRead : pair.left.before.length = start := Prefix.Take.length_take_of_le earlier.val.source.isLt.le
  have rightRead : pair.right.before.length = offset := Prefix.Take.length_take_of_le offsetBound.le
  refine ⟨pair, Fin.ext (pair.left.faceIndex_value.trans leftRead), Fin.ext ?_⟩
  rw [pair.rightFaceIndex_value, leftRead, rightRead]
  omega0

/-- Construct a retained seam from the exact earlier and later original sides with reversed endpoints.

The ordered pair splits retain the same indexed occurrences, even if
additional source sides have identical endpoint coordinates.
-/
public def IndexedSeamPair.ofOrderedSides (earlier later : IndexedSide faces)
    (ordered : earlier.val.source.val < later.val.source.val)
    (reversed : sourceCoordinates faces earlier.val = (sourceCoordinates faces later.val).swap) :
    IndexedSeamPair faces :=
  let saved := orderedPair earlier later ordered reversed
  IndexedSeamPair.ofSides saved.val later earlier saved.property.1 saved.property.2 (Prod.eta _).symm reversed

/-- The ordered seam returns the original earlier side in reverse and the original later side forward. -/
public theorem IndexedSeamPair.ofOrderedSides_readback (earlier later : IndexedSide faces)
    (ordered : earlier.val.source.val < later.val.source.val)
    (reversed : sourceCoordinates faces earlier.val = (sourceCoordinates faces later.val).swap) :
    let seam := IndexedSeamPair.ofOrderedSides earlier later ordered reversed
    seam.reverseSide = earlier ∧ seam.forwardSide = later := by
  let saved := orderedPair earlier later ordered reversed
  have same := IndexedSeamPair.ofSides_readback saved.val later earlier saved.property.1 saved.property.2
    (Prod.eta _).symm reversed
  exact ⟨same.2, same.1⟩

end Purelib.Geometry.Triangles.BoxRefinement
