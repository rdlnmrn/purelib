module

import Purelib.Geometry.Triangles.BoxRefinement.OriginalBoxCorners

/-! Ordinary-import client for the original box-cut corner occurrences. -/

namespace TestPurelib.Geometry.TriangleOriginalBoxCorners

open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- An enclosed proper box supplies the four vertices of the original cut bank. -/
example (box : Box) (proper : box.Proper) (triangle : CoordinateTriangle)
    (enclosed : ∀ i : Fin 4, FaceContains triangle (point (Corners.sideStart box i))) :
    ∀ i : Fin 4, HasVertex (boxLineSequence box triangle).leaves (Corners.sideStart box i) :=
  boxLineSequence_corners box proper triangle enclosed

end TestPurelib.Geometry.TriangleOriginalBoxCorners
