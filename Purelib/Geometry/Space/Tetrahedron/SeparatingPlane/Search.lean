module

public import Purelib.Geometry.Space.Tetrahedron.SeparatingPlane
public import Purelib.Data.List.Deduplicate
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.LinearAlgebra.Coordinates3.Vector.Displacement

/-! # Finite separating-plane candidates for two original tetrahedra -/

namespace Purelib.Geometry.Space.Tetrahedron.Separation

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The six undirected edges use their original vertex index pairs. -/
@[expose] public def edges : List (Fin 4 × Fin 4) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The four tetrahedron faces use their original triples of vertex indices. -/
@[expose] public def faces : List (Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]

/-- Compute the oriented normal of one original triangular face. -/
@[expose] public def faceNormal (vertices : Fin 4 → Vector3 Rational)
    (face : Fin 4 × Fin 4 × Fin 4) : Vector3 Rational :=
  ((vertices face.1).displacement (vertices face.2.1)).cross
    ((vertices face.1).displacement (vertices face.2.2))

/-- Compute the original directed displacement of each undirected edge's selected orientation. -/
@[expose] public def edgeDirections (vertices : Fin 4 → Vector3 Rational) : List (Vector3 Rational) :=
  edges.map fun edge => (vertices edge.1).displacement (vertices edge.2)

/-- The three coordinate directions in their original axis order. -/
@[expose] public def coordinateNormals : List (Vector3 Rational) := [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩]

/-- The actual face normals of both original tetrahedra. -/
@[expose] public def faceNormals (first last : Fin 4 → Vector3 Rational) : List (Vector3 Rational) :=
  faces.map (faceNormal first) ++ faces.map (faceNormal last)

/-- Both signs of each nonzero direction, retaining first occurrences. -/
@[expose] public def orientNormals (axes : List (Vector3 Rational)) : List (Vector3 Rational) :=
  let oriented := axes.flatMap (fun axis => [axis, axis.neg])
  Deduplicate.firstOccurrences (oriented.filter (fun axis => decide (axis ≠ Vector3.zero)))

/-- Candidate axes come from the coordinate axes, original face normals and crossed original edge directions.

Both orientations of each nonzero candidate are tried, retaining only the
first occurrence of any repeated vector.
-/
@[expose] public def candidateNormals (first last : Fin 4 → Vector3 Rational) : List (Vector3 Rational) :=
  let lastEdges := edgeDirections last
  let crossed := (edgeDirections first).flatMap (fun left => lastEdges.map left.cross)
  orientNormals (coordinateNormals ++ faceNormals first last ++ crossed)

/-- Place a plane midway between the two original directional support values.

The first support value is the maximum projection of a first vertex and
the last is the minimum projection of a last vertex. An overlapping
projection can leave the proposed plane rejected by the original checker.
-/
@[expose] public def supportPlane (first last : Fin 4 → Vector3 Rational)
    (normal : Vector3 Rational) : Plane3 Rational :=
  let lower := fun index => normal.dot (first index)
  let upper := fun index => normal.dot (last index)
  let firstSupport := max (max (lower 0) (lower 1)) (max (lower 2) (lower 3))
  let lastSupport := min (min (upper 0) (upper 1)) (min (upper 2) (upper 3))
  ⟨normal, -((firstSupport + lastSupport) / 2)⟩

/-- The original plane and retained result of checking it against both vertex families. -/
public abbrev Candidate (first last : Fin 4 → Vector3 Rational) :=
  (plane : Plane3 Rational) × Outcome first last plane

/-- Check the support plane of each retained candidate direction. -/
@[expose] public def inspectNormals (first last : Fin 4 → Vector3 Rational) (normals : List (Vector3 Rational)) :
    List (Candidate first last) :=
  normals.map fun normal =>
    let plane := supportPlane first last normal
    ⟨plane, check first last plane⟩

/-- Check the six signed coordinate directions on the original tetrahedra. -/
@[expose] public def inspectCoordinateCandidates (first last : Fin 4 → Vector3 Rational) :
    List (Candidate first last) :=
  inspectNormals first last (orientNormals coordinateNormals)

/-- Check the signed face normals on the original tetrahedra before trying crossed edges. -/
@[expose] public def inspectFaceCandidates (first last : Fin 4 → Vector3 Rational) :
    List (Candidate first last) :=
  inspectNormals first last (orientNormals (faceNormals first last))

/-- Check every finite candidate in its original order, retaining the rejected vertex comparisons too. -/
@[expose] public def inspectCandidates (first last : Fin 4 → Vector3 Rational) :
    List (Candidate first last) :=
  inspectNormals first last (candidateNormals first last)

/-- Retain the separating certificates in candidate order using their actual checked outcomes. -/
@[expose] public def acceptedSeparations {first last : Fin 4 → Vector3 Rational}
    (attempt : List (Candidate first last)) :
    List (Separation first last) :=
  attempt.filterMap fun candidate =>
    match candidate.2 with
    | .certified checked _ => some checked
    | .firstVertex _ _ | .lastVertex _ _ => none

/-- The accepted planes belong to the same checked separating certificates. -/
@[expose] public def acceptedPlanes {first last : Fin 4 → Vector3 Rational}
    (attempt : List (Candidate first last)) :
    List (Plane3 Rational) :=
  (acceptedSeparations attempt).map Separation.plane

end Purelib.Geometry.Space.Tetrahedron.Separation
