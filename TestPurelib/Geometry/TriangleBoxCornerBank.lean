module

import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.BoxCorners

/-! An ordinary-import consumer of literal vertices in retained bank recovery. -/

namespace TestPurelib.Geometry.TriangleBoxCornerBank

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- An original triangle vertex survives the actual box cuts and bank attempts. -/
example (box : Box) (triangle : CoordinateTriangle)
    (previous : Refinement triangle (boxLineSequence box triangle).leaves)
    {requests : List RecoveryBankRequest}
    (sequence : RecoveryBankSequence (boxLineSequence box triangle).originalIncidenceWork requests
      (boxLineSequence box triangle).leaves previous
      (boxLineSequence box triangle).originalIncidenceWork.currentBank) :
    HasVertex sequence.faces triangle.first :=
  sequence.vertex_preserved triangle.first
    ((boxLineSequence box triangle).vertices triangle.first ⟨triangle, List.Mem.head _, .inl rfl⟩)

/-- All four box corners survive the actual sequence, including a stopped attempt. -/
example (box : Box) (proper : box.Proper) (triangle : CoordinateTriangle)
    (enclosed : ∀ i : Fin 4, FaceContains triangle (point (Corners.sideStart box i)))
    (previous : Refinement triangle (boxLineSequence box triangle).leaves)
    {requests : List RecoveryBankRequest}
    (sequence : RecoveryBankSequence (boxLineSequence box triangle).originalIncidenceWork requests
      (boxLineSequence box triangle).leaves previous
      (boxLineSequence box triangle).originalIncidenceWork.currentBank) :
    HasVertex sequence.faces (Corners.sideStart box 0) ∧
    HasVertex sequence.faces (Corners.sideStart box 1) ∧
    HasVertex sequence.faces (Corners.sideStart box 2) ∧
    HasVertex sequence.faces (Corners.sideStart box 3) :=
  ⟨sequence.box_corners box proper triangle enclosed previous 0,
    sequence.box_corners box proper triangle enclosed previous 1,
    sequence.box_corners box proper triangle enclosed previous 2,
    sequence.box_corners box proper triangle enclosed previous 3⟩

end TestPurelib.Geometry.TriangleBoxCornerBank
