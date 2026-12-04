module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Coverage
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.TriangleProjectionRadial
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Central.Cone
import Purelib.Data.Fin.Check
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Search
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Locate source triangles in the original target's centered cones -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Data.Fin (Check divNat modNat)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.List.Search (find?_eq_none find?_eq_some_accepts_certificate find?_eq_some_mem_certificate)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (lt_of_not_ge_direct)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (Cone level trianglePosition)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open SectionVolume (RadialCell RadialTriangle)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {right : Prepared input equation} {center : Vector3 Rational}

/-- The cached cone of one original target face, indexed by that face's original occurrence. -/
public abbrev TargetCone (right : Prepared input equation) (center : Vector3 Rational) :=
  (face : Fin right.flat.faceCount) × Cone center (rightFaceCorners right face)

set_option genInjectivity false in
/-- The finite bank of cones from the common rational center to the original target faces.

The list contains an actual normalized cone for each original face.
The coverage certificate retains the original finite face indices.
-/
public structure TargetCones (right : Prepared input equation) (center : Vector3 Rational) where
  /-- The original face occurrences and their cached, ordered facet planes. -/
  rows : List (TargetCone right center)
  /-- Each original target face has its exact occurrence in the finite search bank. -/
  complete : ∀ face, ∃ row ∈ rows, row.1 = face

namespace TargetCones

/-- The original target face and facet with a vanishing cone determinant. -/
public abbrev Refusal (right : Prepared input equation) (center : Vector3 Rational) :=
  (face : Fin right.flat.faceCount) × Cone.Refusal center (rightFaceCorners right face)

/-- Read an actual checked cone on success. -/
private def accepted {corners : Fin 3 → Vector3 Rational} :
    Except (Cone.Refusal center corners) (Cone center corners) → Bool
  | .error _ => false
  | .ok _ => true

/-- Read the exact retained cone admitted by the finite bank check. -/
private def coneOfAccepted {corners : Fin 3 → Vector3 Rational}
    (attempt : Except (Cone.Refusal center corners) (Cone center corners))
    (ready : accepted attempt = true) : Cone center corners :=
  match attempt with
  | .ok cone => cone
  | .error _ => Bool.noConfusion ready

/-- Materialize the centered cone of every original target triangle once, in original order.

Rejection keeps the exact target occurrence and its singular normalizer.
Success uses the same cached inspections in the finite cone search list.
-/
public def inspect (right : Prepared input equation) (center : Vector3 Rational) :
    Except (Refusal right center) (TargetCones right center) :=
  let attempts := DependentVector.ofFn (fun face => Cone.inspect center (rightFaceCorners right face))
  match Check.check (fun face => accepted (attempts.get face) = true) with
  | .invalid face failed =>
    match read : attempts.get face with
    | .error obstruction => .error ⟨face, obstruction⟩
    | .ok _ => False.elim (failed (congrArg accepted read |>.trans rfl))
  | .valid ready =>
    let entry (face : Fin right.flat.faceCount) : TargetCone right center :=
      ⟨face, coneOfAccepted (attempts.get face) (ready face)⟩
    .ok ⟨List.ofFn entry, fun face => ⟨entry face, mem_ofFn.mpr ⟨face, rfl⟩, rfl⟩⟩

/-- The exact cone returned by the original finite scan contains the requested source point. -/
public abbrev Located (saved : TargetCones right center) (point : Vector3 Rational) :=
  { row : TargetCone right center // row ∈ saved.rows ∧ row.2.Contains point }

/-- Scan the original cached cones once at this source point.

A failed scan proves that each occurrence in the actual complete target
bank fails at least one original, normalized cone inequality.
-/
public def locate (saved : TargetCones right center) (point : Vector3 Rational) :
    Except (PLift (∀ row ∈ saved.rows, ¬ row.2.Contains point)) (saved.Located point) :=
  let keep (row : TargetCone right center) := decide (row.2.Contains point)
  match found : saved.rows.find? keep with
  | none => .error ⟨fun row member contains =>
    Bool.noConfusion ((find?_eq_none.mp found row member).symm.trans (decide_eq_true contains))⟩
  | some row => .ok ⟨row, find?_eq_some_mem_certificate found,
    of_decide_eq_true (find?_eq_some_accepts_certificate (predicate := keep) found)⟩

/-- The exact rational barycenter of the original ordered source corners. -/
@[expose] public def barycenter (points : Fin 3 → Vector3 Rational) : Vector3 Rational :=
  trianglePosition points (fun _ => 1 / 3)

set_option genInjectivity false in
/-- The reason a source triangle needs the exact normalized facet plane of its selected cone. -/
public structure Crossing (saved : TargetCones right center) (points : Fin 3 → Vector3 Rational) where
  /-- The original target cone containing the source barycenter. -/
  target : saved.Located (barycenter points)
  /-- The actual target cone facet crossed by the source triangle. -/
  facet : Fin 3
  /-- The original source corner on the negative side of that facet. -/
  corner : Fin 3
  /-- The exact negative normalized facet inequality. -/
  negative : level (target.val.2.planes facet) (points corner) < 0

namespace Crossing

/-- Read the actual facet plane crossed by this source triangle. -/
@[expose] public def plane {saved : TargetCones right center} {points : Fin 3 → Vector3 Rational}
    (crossing : Crossing saved points) :=
  crossing.target.val.2.planes crossing.facet

/-- The reported source triangle has corners on both open sides of the retained plane. -/
public theorem straddles {saved : TargetCones right center} {points : Fin 3 → Vector3 Rational}
    (crossing : Crossing saved points) :
    ¬ ((∀ slot, 0 ≤ level crossing.plane (points slot)) ∨
      (∀ slot, level crossing.plane (points slot) ≤ 0)) :=
  crossing.target.val.2.straddles crossing.target.property.2 crossing.facet crossing.corner crossing.negative

end Crossing

/-- The actual original ambient tetrahedron associated with this target face occurrence. -/
public def cell (right : Prepared input equation) (face : Fin right.flat.faceCount) : Index input.partition :=
  (right.flat.locate face).1

set_option genInjectivity false in
/-- The original target owner and its checked centered image of all three source corners. -/
public structure Placed (saved : TargetCones right center) (points : Fin 3 → Vector3 Rational) where
  /-- The original target face selected by the source barycenter. -/
  target : saved.Located (barycenter points)
  /-- The cached original affine tetrahedron with its negative center reading. -/
  original : RadialCell right.sections center (divNat (cell right target.val.1)) (modNat (cell right target.val.1))
  /-- Each original source corner lies in the selected normalized cone. -/
  inside : ∀ corner, target.val.2.Contains (points corner)
  /-- The actual positive original ray projection for each source corner. -/
  projected : RadialTriangle original (fun corner => spatialCoordinate (points corner))

set_option genInjectivity false in
/-- The actual placement or the geometric reason for a rejected centered source triangle. -/
public inductive Inspection (saved : TargetCones right center) (points : Fin 3 → Vector3 Rational) where
  /-- Every original target cone rejects the exact source barycenter. -/
  | uncovered (failed : ∀ row ∈ saved.rows, ¬ row.2.Contains (barycenter points))
  /-- An original corner crosses the selected cone's exact normalized facet plane. -/
  | crossing (cut : Crossing saved points)
  /-- The selected original tetrahedron fails the strict negative center condition. -/
  | centerSign (target : saved.Located (barycenter points)) (value : Rational)
      (read : value = right.sections.affineExtension (divNat (cell right target.val.1))
        (modNat (cell right target.val.1)) (spatialCoordinate center)) (nonnegative : 0 ≤ value)
  /-- An original source corner's ray fails in the selected original target tetrahedron. -/
  | ray (target : saved.Located (barycenter points))
      (original : RadialCell right.sections center (divNat (cell right target.val.1))
        (modNat (cell right target.val.1)))
      (failure : RadialTriangle.Refusal original (fun corner => spatialCoordinate (points corner)))
  /-- The actual source triangle has a checked image in one original target tetrahedron. -/
  | placed (image : Placed saved points)

/-- Locate the exact source barycenter, then check the three matching cone and original tetrahedron rows. -/
public def inspectTriangle (saved : TargetCones right center) (points : Fin 3 → Vector3 Rational) :
    Inspection saved points :=
  match saved.locate (barycenter points) with
  | .error rejected => .uncovered rejected.down
  | .ok target =>
    match Check.check (fun corner => target.val.2.Contains (points corner)) with
    | .invalid corner outside =>
      match Check.check (fun facet => 0 ≤ level (target.val.2.planes facet) (points corner)) with
      | .invalid facet negative => .crossing ⟨target, facet, corner, lt_of_not_ge_direct negative⟩
      | .valid inside => False.elim (outside inside)
    | .valid inside =>
      let index := cell right target.val.1
      match RadialCell.inspect right.sections center (divNat index) (modNat index) with
      | .inr failed => .centerSign target failed.val failed.property.1 failed.property.2
      | .inl original =>
        match RadialTriangle.inspect original right.proper (fun corner => spatialCoordinate (points corner)) with
        | .error failed => .ray target original failed
        | .ok projected => .placed ⟨target, original, inside, projected⟩

end TargetCones
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
