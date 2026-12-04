module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.SharedFace

/-! # Change of graph axis at the actual common tetrahedral samples -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric CommonFace)
open Purelib.Polynomial.Multivariate (Sparse)
open TetrahedronInspection (VertexReadings MixedAttempt)

variable {equation : Sparse Rational 3} {first last : Box} {firstIndex lastIndex : Fin 6}
  {firstReadings : VertexReadings equation first firstIndex} {lastReadings : VertexReadings equation last lastIndex}
  {firstAttempt : MixedAttempt firstReadings} {lastAttempt : MixedAttempt lastReadings}

/-- The actual simplex sample belongs to its original box in all three coordinates. -/
private theorem sample_in_cell (cell : Box) (index : Fin 6) (sample : Barycentric) :
    cell.Contains (spatialCoordinate (sample.position (cell.tetrahedronVertices index))) := by
  rw [cell.tetrahedron_position_eq]
  intro axis
  rw [spatialCoordinate_assembled (fun coordinate => sample.affine
    (cell.tetrahedronCoordinate index coordinate)) axis]
  exact cell.tetrahedron_contains index sample axis

/-- The original facet clock gives a common observation for both covering graph boxes.

The two retained samples at the same finite facet depth have exactly the
same ambient position, including when the original crossing has no
rational zero. The projected graph lifts can use different normal axes
and different finite graph depths.
-/
public theorem sharedFace_liftAt_le {firstBox lastBox : Box} {firstNormal lastNormal : Fin 3}
    (firstPatch : Patch equation firstBox firstNormal) (lastPatch : Patch equation lastBox lastNormal)
    (firstCover : first.Refines firstBox) (lastCover : last.Refines lastBox)
    (firstReady : firstAttempt.Admitted) (lastReady : lastAttempt.Admitted) (proper : first.Proper)
    (face : CommonFace (first.tetrahedronVertices firstIndex) (last.tetrahedronVertices lastIndex))
    {left right : Barycentric}
    (common : left.position (first.tetrahedronVertices firstIndex) =
      right.position (last.tetrahedronVertices lastIndex))
    (leftMixed : left.Mixed firstReadings.label) (rightMixed : right.Mixed lastReadings.label)
    (facetDepth firstDepth lastDepth : Nat) :
    let sample := firstReady.lowerSample left leftMixed facetDepth
    let observation := spatialCoordinate (sample.position (first.tetrahedronVertices firstIndex))
    ∃ (inFirst : firstBox.Contains observation) (inLast : lastBox.Contains observation),
      ∀ axis,
        let firstTag := firstPatch.project observation
        let lastTag := lastPatch.project observation
        let firstPoint := firstPatch.liftAt firstTag (firstPatch.project_inside inFirst) firstDepth
        let lastPoint := lastPatch.liftAt lastTag (lastPatch.project_inside inLast) lastDepth
        let residual := ratAbs (equation.eval observation)
        ratAbs (firstPoint axis - lastPoint axis) ≤
          firstPatch.liftAtAllowance residual firstDepth axis + lastPatch.liftAtAllowance residual lastDepth axis := by
  dsimp only
  let firstSample := firstReady.lowerSample left leftMixed facetDepth
  let lastSample := lastReady.lowerSample right rightMixed facetDepth
  let observation := spatialCoordinate (firstSample.position (first.tetrahedronVertices firstIndex))
  have agreement := firstReady.sharedFace_lowerSample lastReady proper face common leftMixed rightMixed facetDepth
  have leftInside := firstCover.contains (sample_in_cell first firstIndex firstSample)
  have rightInside : lastBox.Contains observation := by
    have contained := lastCover.contains (sample_in_cell last lastIndex lastSample)
    have same : observation = spatialCoordinate (lastSample.position (last.tetrahedronVertices lastIndex)) :=
      congrArg spatialCoordinate agreement
    rw [same]
    exact contained
  refine ⟨leftInside, rightInside, fun axis => ?_⟩
  exact firstPatch.overlap_liftAt_le lastPatch leftInside rightInside le_rfl firstDepth lastDepth axis

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
