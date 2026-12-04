module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.HomotopyCellLeafPlane
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Recover one exact transverse rectangular section of a sampled interpolation -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples.LeafParents

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational mul_left_cancel_of_nonzero)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {first last : box.Partition} {equation : Sparse Rational 3}
  {source : SectionVolume equation first} {target : SectionVolume equation last}
  {shared : CommonRefinement first last} {saved : Samples source target shared}
  {leaf : Fin shared.partition.leaves.length}

/-- Blend each component of the two actual retained original box-plane normals. -/
public def normal (ready : LeafParents saved leaf) (time : Rational) : Vector3 Rational :=
  ⟨value ready.firstPlane.plane.normal.t ready.lastPlane.plane.normal.t time,
    value ready.firstPlane.plane.normal.r ready.lastPlane.plane.normal.r time,
    value ready.firstPlane.plane.normal.s ready.lastPlane.plane.normal.s time⟩

/-- Blend the actual two original affine offsets at the same requested time. -/
public def offset (ready : LeafParents saved leaf) (time : Rational) : Rational :=
  value ready.firstPlane.plane.constant ready.lastPlane.plane.constant time

/-- The two actual original readings recover the retained blended plane at every contained point. -/
public theorem value_level (ready : LeafParents saved leaf) (proper : box.Proper)
    (point : Fin 3 → Rational) (inside : (shared.partition.leaves.get leaf).Contains point) (time : Rational) :
    value (source.affineValue (ready.firstAt proper point inside))
        (target.affineValue (ready.lastAt proper point inside)) time =
      (ready.normal time).dot ⟨point 0, point 1, point 2⟩ + ready.offset time := by
  let firstLeaf := (shared.firstParents leaf).val
  let lastLeaf := (shared.lastParents leaf).val
  let initial := ready.firstPlane.plane
  let final := ready.lastPlane.plane
  have firstRead : source.affineValue (ready.firstAt proper point inside) =
      initial.normal.dot ⟨point 0, point 1, point 2⟩ + initial.constant := by
    refine (ready.firstValue_eq proper point inside).trans ?_
    rw [← source.affineExtensionPlane_level firstLeaf 0, ← ready.firstPlane.original]
  have lastRead : target.affineValue (ready.lastAt proper point inside) =
      final.normal.dot ⟨point 0, point 1, point 2⟩ + final.constant := by
    refine (ready.lastValue_eq proper point inside).trans ?_
    rw [← target.affineExtensionPlane_level lastLeaf 0, ← ready.lastPlane.original]
  rw [firstRead, lastRead]
  unfold normal offset value Vector3.dot
  dsimp only [initial, final]
  ring1

set_option genInjectivity false in
/-- The exact root of the axial restriction of an original blended plane. -/
public structure AxialRoot (ready : LeafParents saved leaf) (time : Rational) (axis : Fin 3) where
  /-- The actual rational height of every original transverse point of the section. -/
  height : Rational
  /-- No transverse coordinate contributes to this actual plane. -/
  transverse : ∀ coordinate, coordinate ≠ axis → spatialCoordinate (ready.normal time) coordinate = 0
  /-- The actual axial coefficient is nonzero. -/
  nonzero : spatialCoordinate (ready.normal time) axis ≠ 0
  /-- The retained height is a zero of the actual normalized plane. -/
  reads : spatialCoordinate (ready.normal time) axis * height + ready.offset time = 0

set_option genInjectivity false in
/-- A whole rectangular transverse zero section at one clock in one common box leaf. -/
public structure AxialSection (ready : LeafParents saved leaf) (time : Rational) (axis : Fin 3)
    extends AxialRoot ready time axis where
  /-- The retained root height belongs to the original chart domain. -/
  inside : ((shared.partition.leaves.get leaf).axis axis).Contains height

set_option genInjectivity false in
/-- The exact axial-section check keeps the actual first transverse, constant-axis or height failure. -/
public inductive AxialOutcome (ready : LeafParents saved leaf) (time : Rational) (axis : Fin 3) where
  /-- A nonzero transverse coordinate is present in this actual original blended plane. -/
  | transverse (coordinate : Fin 3) (off : coordinate ≠ axis)
      (nonzero : spatialCoordinate (ready.normal time) coordinate ≠ 0)
  /-- The axial coefficient also vanishes. The field is constant in the axial direction. -/
  | constant (zero : spatialCoordinate (ready.normal time) axis = 0)
  /-- The actual root height is outside the common original leaf. -/
  | outside (root : AxialRoot ready time axis)
      (missing : ¬ ((shared.partition.leaves.get leaf).axis axis).Contains root.height)
  /-- The exact original rectangular zero section. -/
  | section (disk : AxialSection ready time axis)

/-- Read the rational height after checking the two actual transverse plane coefficients and axial slope. -/
public def inspectAxial (ready : LeafParents saved leaf) (time : Rational) (axis : Fin 3) :
    AxialOutcome ready time axis := by
  let normal := ready.normal time
  let fits (coordinate : Fin 3) := coordinate.val = axis.val ∨ spatialCoordinate normal coordinate = 0
  letI : DecidablePred fits := fun coordinate =>
    inferInstanceAs (Decidable (coordinate.val = axis.val ∨ spatialCoordinate normal coordinate = 0))
  match Check.check fits with
  | .invalid coordinate failed =>
    exact .transverse coordinate (fun same => failed (.inl (congrArg Fin.val same))) (fun zero => failed (.inr zero))
  | .valid all =>
    have transverse (coordinate : Fin 3) (off : coordinate ≠ axis) :
        spatialCoordinate normal coordinate = 0 :=
      (all coordinate).elim (fun same => (off (Fin.ext same)).elim) id
    let slope := spatialCoordinate normal axis
    if flat : slope = 0 then exact .constant flat
    else
      let height := -ready.offset time / slope
      have reads : slope * height + ready.offset time = 0 := by
        have product : height * slope = -ready.offset time :=
          Purelib.Data.Rat.Fraction.Field.div_mul_cancel_of_ne _ _ flat
        rw [mul_comm slope, product]
        ring1
      let root : AxialRoot ready time axis := ⟨height, transverse, flat, reads⟩
      if inside : ((shared.partition.leaves.get leaf).axis axis).Contains root.height then
        exact .section ⟨root, inside⟩
      else exact .outside root inside

namespace AxialRoot

variable {ready : LeafParents saved leaf} {time : Rational} {axis : Fin 3}

/-- The actual original sampled blend is zero precisely at the retained height throughout this leaf. -/
public theorem zero_iff (root : AxialRoot ready time axis) (proper : box.Proper)
    (point : Fin 3 → Rational) (inside : (shared.partition.leaves.get leaf).Contains point) :
    value (source.affineValue (ready.firstAt proper point inside))
      (target.affineValue (ready.lastAt proper point inside)) time = 0 ↔ point axis = root.height := by
  let normal := ready.normal time
  let axial := spatialCoordinate normal axis
  have reads : normal.dot ⟨point 0, point 1, point 2⟩ = axial * point axis := by
    rcases (by decide +kernel : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2) axis with same | same | same
    · cases same
      have y := root.transverse 1 (by decide +kernel)
      have z := root.transverse 2 (by decide +kernel)
      change normal.r = 0 at y
      change normal.s = 0 at z
      change normal.t * point 0 + normal.r * point 1 + normal.s * point 2 = normal.t * point 0
      rw [y, z, zero_mul, zero_mul, add_zero, add_zero]
    · cases same
      have x := root.transverse 0 (by decide +kernel)
      have z := root.transverse 2 (by decide +kernel)
      change normal.t = 0 at x
      change normal.s = 0 at z
      change normal.t * point 0 + normal.r * point 1 + normal.s * point 2 = normal.r * point 1
      rw [x, z, zero_mul, zero_mul, zero_add, add_zero]
    · cases same
      have x := root.transverse 0 (by decide +kernel)
      have y := root.transverse 1 (by decide +kernel)
      change normal.t = 0 at x
      change normal.r = 0 at y
      change normal.t * point 0 + normal.r * point 1 + normal.s * point 2 = normal.s * point 2
      rw [x, y, zero_mul, zero_mul, zero_add, zero_add]
  rw [ready.value_level proper point inside time, reads]
  constructor
  · intro zero
    apply mul_left_cancel_of_nonzero root.nonzero
    calc
      _ = (axial * point axis + ready.offset time) - ready.offset time := by ring1
      _ = (axial * root.height + ready.offset time) - ready.offset time :=
        congrArg (fun scalar => scalar - ready.offset time) (zero.trans root.reads.symm)
      _ = _ := by ring1
  · intro same
    rw [same]
    exact root.reads

/-- An outside axial root excludes zeros in the entire original common leaf. -/
public theorem noZero (root : AxialRoot ready time axis)
    (outside : ¬ ((shared.partition.leaves.get leaf).axis axis).Contains root.height) (proper : box.Proper)
    (point : Fin 3 → Rational) (inside : (shared.partition.leaves.get leaf).Contains point) :
    value (source.affineValue (ready.firstAt proper point inside))
      (target.affineValue (ready.lastAt proper point inside)) time ≠ 0 := by
  intro zero
  apply outside
  have retained := inside axis
  change ((shared.partition.leaves.get leaf).axis axis).Contains (point axis) at retained
  rw [(root.zero_iff proper point inside).mp zero] at retained
  exact retained

end AxialRoot

namespace AxialSection

variable {ready : LeafParents saved leaf} {time : Rational} {axis : Fin 3}

/-- Lift any original transverse query to the actual whole rectangular zero section. -/
@[expose] public def lift (disk : AxialSection ready time axis) (base : Fin 3 → Rational) (coordinate : Fin 3) :
    Rational :=
  if coordinate = axis then disk.height else base coordinate

/-- The lifted original transverse point stays in the same original common leaf. -/
public theorem lift_inside (disk : AxialSection ready time axis) {base : Fin 3 → Rational}
    (inside : ∀ coordinate, coordinate ≠ axis → ((shared.partition.leaves.get leaf).axis coordinate).Contains
      (base coordinate)) : (shared.partition.leaves.get leaf).Contains (disk.lift base) := by
  intro coordinate
  unfold lift
  by_cases normal : coordinate = axis
  · cases normal
    rw [ite_eq_left rfl]
    exact disk.inside
  · rw [ite_eq_right normal]
    exact inside coordinate normal

/-- The lifted point reads the retained root height. -/
public theorem lift_height (disk : AxialSection ready time axis) (base : Fin 3 → Rational) :
    disk.lift base axis = disk.height :=
  ite_eq_left rfl

/-- The lifted transverse query has exact zero blend on the two original charts. -/
public theorem lift_zero (disk : AxialSection ready time axis) (proper : box.Proper) (base : Fin 3 → Rational)
    (inside : ∀ coordinate, coordinate ≠ axis → ((shared.partition.leaves.get leaf).axis coordinate).Contains
      (base coordinate)) :
    value (source.affineValue (ready.firstAt proper (disk.lift base) (disk.lift_inside inside)))
      (target.affineValue (ready.lastAt proper (disk.lift base) (disk.lift_inside inside))) time = 0 :=
  (disk.toAxialRoot.zero_iff proper (disk.lift base) (disk.lift_inside inside)).mpr (disk.lift_height base)

/-- Every original point of the actual zero section is recovered by its transverse coordinates. -/
public theorem lift_read (disk : AxialSection ready time axis) {point : Fin 3 → Rational}
    (height : point axis = disk.height) (coordinate : Fin 3) : disk.lift point coordinate = point coordinate := by
  unfold lift
  by_cases normal : coordinate = axis
  · cases normal
    rw [ite_eq_left rfl, height]
  · rw [ite_eq_right normal]

/-- A second axial section over the same transverse coordinates preserves each transverse coordinate. -/
public theorem lift_transverse (disk : AxialSection ready time axis) (base : Fin 3 → Rational)
    {coordinate : Fin 3} (off : coordinate ≠ axis) : disk.lift base coordinate = base coordinate :=
  ite_eq_right off

/-- Lifting into two sections with the same axis commutes with discarding the first height. -/
public theorem lift_lift {otherLeaf : Fin shared.partition.leaves.length} {other : LeafParents saved otherLeaf}
    {otherTime : Rational} (disk : AxialSection ready time axis) (next : AxialSection other otherTime axis)
    (base : Fin 3 → Rational) (coordinate : Fin 3) :
    next.lift (disk.lift base) coordinate = next.lift base coordinate := by
  by_cases axial : coordinate = axis
  · cases axial
    exact (next.lift_height _).trans (next.lift_height _).symm
  · exact (next.lift_transverse _ axial).trans
      ((disk.lift_transverse _ axial).trans (next.lift_transverse _ axial).symm)

end AxialSection
end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples.LeafParents
