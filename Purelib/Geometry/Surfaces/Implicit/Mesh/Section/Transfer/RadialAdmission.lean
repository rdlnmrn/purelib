module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialRoot
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.TriangleProjectionRadialAdmission

/-! # Target cone placement from a checked radial admission -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetCones

open Purelib.Geometry.Space (Box)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open SectionVolume (radialDirection)
open SectionVolume.RadialCenter (Admission)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {right : Prepared input equation} {center : Vector3 Rational}

set_option genInjectivity false in
/-- An original target cone witnessed by the exact positive zero on a checked nonstationary ray. -/
public structure RayPlacement (cones : TargetCones right center) (saved : Admission right.sections center)
    (point : Vector3 Rational) where
  /-- The actual original sampled ray zero and retained endpoint readbacks. -/
  hit : saved.RayHit (radialDirection center (spatialCoordinate point))
  /-- The same zero's selected original face, convex weights, and containing cone. -/
  location : RootLocation cones hit.root

/-- A nonstationary rational ray from the admitted centre reaches an actual original target cone. -/
public def findRay (cones : TargetCones right center) (saved : Admission right.sections center)
    (point : Vector3 Rational) (nonzero : ¬ ∀ axis, radialDirection center (spatialCoordinate point) axis = 0) :
    RayPlacement cones saved point :=
  let hit := saved.find (radialDirection center (spatialCoordinate point)) nonzero
  ⟨hit, cones.locateRoot hit.root⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetCones
