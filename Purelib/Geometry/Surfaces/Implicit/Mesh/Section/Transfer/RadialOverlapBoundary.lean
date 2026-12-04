module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialFace
import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Central.Clip
import Purelib.Geometry.Triangles.BoxRefinement.Halfspaces.Polygon
import Purelib.Data.Vector.Basic

/-! # Boundary proposals from the exact overlap of original centered faces -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.OverlapBoundary

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (Cone level trianglePosition)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation} {center : Vector3 Rational}

set_option genInjectivity false in
/-- One original cone with its cached affine projection preparation or exact failed sign. -/
public structure Face {input : SectionInput box} (prepared : Prepared input equation)
    (center : Vector3 Rational) where
  /-- The actual original section face and its retained cone. -/
  cone : TargetCone prepared center
  /-- The original affine cell preparation at this exact face and center. -/
  prepared : Except (TargetCone.CenterRefusal cone) (TargetCone.Cell cone)

/-- Read the original plane and its center value once for this face. -/
private def cache {input : SectionInput box} {prepared : Prepared input equation}
    (cone : TargetCone prepared center) : Face prepared center :=
  ⟨cone, cone.prepare⟩

set_option genInjectivity false in
/-- A proposed overlap boundary of two original faces in the physical first mesh.

The ordered vertices arise in the first face's affine chart. The source
and target face indices belong to the two independently prepared meshes.
A point or segment can supply shared boundary knots to adjacent patches.
-/
public structure Polygon (first : Prepared firstInput equation) (last : Prepared lastInput equation)
    (center : Vector3 Rational) where
  /-- The original first face and its exact center cone. -/
  before : Face first center
  /-- The original second face and its exact center cone. -/
  after : Face last center
  /-- The ordered physical boundary proposal, potentially degenerate. -/
  corners : List (Vector3 Rational)

/-- The original affine chart maps normalized two-dimensional values to the first physical face. -/
private def spatial (corners : Fin 3 → Vector3 Rational) (point : Canonical) : Vector3 Rational :=
  trianglePosition corners
    (Fin.cases (1 - point.re - point.im) (Fin.cases point.re (fun _ => point.im)))

/-- Reject pairs with an original facet that is strictly negative at all three first face corners. -/
private def canMeet {target : Fin 3 → Vector3 Rational} (cone : Cone center target)
    (corners : VectorData (Vector3 Rational) 3) : Bool :=
  (List.ofFn fun facet : Fin 3 => facet).all fun facet =>
    let plane := cone.planes facet
    decide (0 ≤ level plane (corners 0)) ||
      decide (0 ≤ level plane (corners 1)) ||
      decide (0 ≤ level plane (corners 2))

/-- Compute one local contour using the actual target cone facet inequalities. -/
private def clip (before : Face first center) (after : Face last center)
    (firstCorners : VectorData (Vector3 Rational) 3) : Option (Polygon first last center) :=
  if canMeet after.cone.2 firstCorners then
    let restricted := after.cone.2.restrict firstCorners
    match Cone.clip restricted TargetFaceRows.reference with
    | .excluded _ _ => none
    | .clipped _ clipped =>
      let corners := clipped.boundary.map (fun vertex => spatial firstCorners vertex.position)
      match corners with
      | [] => none
      | first :: tail => some ⟨before, after, first :: tail⟩
  else none

/-- Generate local physical boundary proposals in original first-face and second-face order.

The first form of rejection checks the exact signs at the original first
face corners. Remaining pairs use the finite closed halfspace clip in
that face's normalized chart.
-/
public def propose (before : TargetCones first center) (after : TargetCones last center) :
    List (Polygon first last center) :=
  let targets := after.rows.map cache
  (before.rows.map fun source =>
    let saved := cache source
    let corners := vectorOfFn (rightFaceCorners first source.1)
    targets.filterMap (fun target => clip saved target corners)).flatten

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.OverlapBoundary
