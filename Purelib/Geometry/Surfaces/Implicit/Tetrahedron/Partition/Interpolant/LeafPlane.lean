module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.TriangleProjectionPlane
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Field

/-! # Exact affine compression of an original sampled box leaf -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {volume : SectionVolume equation partition} {leaf : Fin partition.leaves.length}

set_option genInjectivity false in
/-- All six actual tetrahedral extensions of one original leaf read a single retained affine plane.

The first original plane remains the representative. Equality of the
complete coefficients retains both the constant and its original scale.
-/
public structure LeafPlane (volume : SectionVolume equation partition) (leaf : Fin partition.leaves.length) where
  /-- The cached original plane of tetrahedron zero. -/
  plane : Plane3 Rational
  /-- The representative retains its actual original first tetrahedron. -/
  original : plane = volume.affineExtensionPlane leaf 0
  /-- Every tetrahedron of the same original leaf has this identical signed affine extension. -/
  agrees : ∀ index, volume.affineExtensionPlane leaf index = plane

namespace LeafPlane

/-- Compare the four actual coefficients of two rational affine planes. -/
private def planeDecision (first last : Plane3 Rational) : Decidable (first = last) := by
  cases first with
  | mk firstNormal firstConstant =>
    cases last with
    | mk lastNormal lastConstant =>
      if normal : firstNormal = lastNormal then
        if constant : firstConstant = lastConstant then
          exact .isTrue (congrArg₂ Plane3.mk normal constant)
        else exact .isFalse (fun equal => constant (congrArg Plane3.constant equal))
      else exact .isFalse (fun equal => normal (congrArg Plane3.normal equal))

set_option genInjectivity false in
/-- The original sampled leaf has one affine plane or an actual differing original tetrahedron. -/
public inductive Outcome (volume : SectionVolume equation partition) (leaf : Fin partition.leaves.length) where
  /-- All six actual original planes coincide. -/
  | affine (ready : LeafPlane volume leaf)
  /-- The given original tetrahedron has coefficients different from the cached first plane. -/
  | different (plane : { value : Plane3 Rational // value = volume.affineExtensionPlane leaf 0 })
      (index : Fin 6) (failed : volume.affineExtensionPlane leaf index ≠ plane.val)

/-- Compare every original tetrahedral extension with the same cached first original coefficients. -/
public def inspect (volume : SectionVolume equation partition) (leaf : Fin partition.leaves.length) :
    Outcome volume leaf :=
  let plane := volume.affineExtensionPlane leaf 0
  letI (index : Fin 6) : Decidable (volume.affineExtensionPlane leaf index = plane) :=
    planeDecision (volume.affineExtensionPlane leaf index) plane
  match Check.check (fun index => volume.affineExtensionPlane leaf index = plane) with
  | .valid ready => .affine ⟨plane, rfl, ready⟩
  | .invalid index failed => .different ⟨plane, rfl⟩ index failed

/-- Any original tetrahedral extension has the common normalized reading throughout its original leaf chart. -/
public theorem extension_eq (ready : LeafPlane volume leaf) (index : Fin 6) (point : Fin 3 → Rational) :
    volume.affineExtension leaf index point = volume.affineExtension leaf 0 point := by
  rw [← volume.affineExtensionPlane_level, ← volume.affineExtensionPlane_level,
    ready.agrees index, ← ready.original]

/-- Any checked location in the original leaf reads its common original signed affine extension. -/
public theorem value_eq (ready : LeafPlane volume leaf) (proper : box.Proper) {point : Fin 3 → Rational}
    (located : (partition.leaves.get leaf).TetrahedronLocation point) :
    volume.affineValue ⟨leaf, located⟩ = volume.affineExtension leaf 0 point :=
  (volume.affineExtension_eq_value proper leaf located).symm.trans (ready.extension_eq located.index point)

end LeafPlane

end Purelib.Geometry.Surfaces.Implicit.SectionVolume
