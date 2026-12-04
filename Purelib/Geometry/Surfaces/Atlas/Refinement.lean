module

public import Purelib.Geometry.Surfaces.Atlas.Partition
public import Purelib.Geometry.Rational.Box.Subdivision.Coordinate
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic

/-! # Refinement of original physical cell fibers by coordinate cuts -/

namespace Purelib.Geometry.Surfaces.Atlas

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (CoordinateCut)

universe u v

variable {Ambient : Type u} {Cell : Type v} {faceCount : Nat}
  {position : Fin faceCount → Point Rational → Ambient} {regions : Fin faceCount → Ambient → Prop}
  {cellFace : Cell → Fin faceCount} {boxes : Cell → Box} {maps : Cell → RationalMap} {word : List Cell}

/-- Split each original cell occurrence into its two coordinate children in order. -/
public def coordinateCutWord (word : List Cell) : List (Cell × Fin 2) :=
  word.flatMap fun cell => List.ofFn fun index : Fin 2 => (cell, index)

/-- Both original child positions occur under the same parent occurrence word. -/
private theorem child_mem (parent : Cell) (member : parent ∈ word) (index : Fin 2) :
    (parent, index) ∈ coordinateCutWord word :=
  Flatten.mem_flatMap.mpr ⟨parent, member, OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩⟩

/-- An original child occurrence retains its parent membership. -/
private theorem parent_mem {child : Cell × Fin 2} (member : child ∈ coordinateCutWord word) :
    child.1 ∈ word := by
  obtain ⟨parent, retained, childMember⟩ := Flatten.mem_flatMap.mp member
  obtain ⟨_, equal⟩ := OfFn.Basic.mem_ofFn.mp childMember
  exact congrArg Prod.fst equal ▸ retained

variable (cuts : ∀ cell, CoordinateCut (boxes cell))

/-- Locate the same retained physical preimage at its original coordinate-cut child.

The selected parent and parameter are unchanged. The additional index
records the actual child containing that original parameter, with the same
map, face assignment and physical image.
-/
public def CellPreimage.cut {face : Fin faceCount} {ambient : Ambient}
    (saved : CellPreimage position cellFace boxes maps word face ambient) :
    CellPreimage position (fun child : Cell × Fin 2 => cellFace child.1)
      (fun child => (cuts child.1).child child.2) (fun child => maps child.1) (coordinateCutWord word)
      face ambient :=
  let child := (cuts saved.1).locate ⟨saved.2.val.x, saved.2.val.y⟩ saved.2.property.2.2.1
  ⟨(saved.1, child.val), saved.2.val, child_mem saved.1 saved.2.property.1 child.val,
    saved.2.property.2.1, child.property, saved.2.property.2.2.2.1, saved.2.property.2.2.2.2⟩

/-- A coordinate cut retains the original owner and the original mapped parameter. -/
public theorem CellPreimage.cut_original {face : Fin faceCount} {ambient : Ambient}
    (saved : CellPreimage position cellFace boxes maps word face ambient) :
    (saved.cut cuts).1.1 = saved.1 ∧ (saved.cut cuts).2.val = saved.2.val :=
  ⟨rfl, rfl⟩

/-- Transport executable coverage through the actual coordinate cuts with the original coordinate query. -/
public def CellCoverage.cut (original : CellCoverage position regions cellFace boxes maps word) :
    CellCoverage position regions (fun child : Cell × Fin 2 => cellFace child.1)
      (fun child => (cuts child.1).child child.2) (fun child => maps child.1) (coordinateCutWord word) :=
  fun face ambient inside => (original face ambient inside).cut cuts

/-- The refined selector applies the original coverage query once and then locates its exact child. -/
public theorem CellCoverage.cut_at (original : CellCoverage position regions cellFace boxes maps word)
    (face : Fin faceCount) (ambient : Ambient) (inside : regions face ambient) :
    original.cut cuts face ambient inside = (original face ambient inside).cut cuts := (rfl)

/-- The original physical containment proof still applies on every restricted child box. -/
public theorem CellImages.cut (original : CellImages position regions cellFace boxes maps word) :
    CellImages position regions (fun child : Cell × Fin 2 => cellFace child.1)
      (fun child => (cuts child.1).child child.2) (fun child => maps child.1) (coordinateCutWord word) := by
  intro child member point inside
  exact original child.1 (parent_mem member) point (((cuts child.1).child_refines child.2).contains inside)

/-- The actual child interiors stay disjoint in the original physical faces.

Different parent cells use their original disjoint physical interiors.
Within one original parent, original chart injectivity identifies its
parameter and the coordinate cut separates the two strict child boxes.
-/
public theorem CellDisjoint.cut [DecidableEq Cell] (original : CellDisjoint position cellFace boxes maps word)
    (injective : CellInjective position cellFace boxes maps word) :
    CellDisjoint position (fun child : Cell × Fin 2 => cellFace child.1)
      (fun child => (cuts child.1).child child.2) (fun child => maps child.1) (coordinateCutWord word) := by
  rintro ⟨first, left⟩ firstMember ⟨last, right⟩ lastMember different sameFace
    firstPoint firstInside firstDefined lastPoint lastInside lastDefined same
  have firstParent := (cuts first).child_strict_parent left firstInside
  have lastParent := (cuts last).child_strict_parent right lastInside
  by_cases equal : first = last
  · subst last
    have sameParameter := injective first (parent_mem firstMember) firstPoint lastPoint
      firstParent firstDefined lastParent lastDefined same
    subst lastPoint
    have sameIndex := (cuts first).strict_index_unique _ left right firstInside lastInside
    exact different (congrArg (Prod.mk first) sameIndex)
  · exact original first (parent_mem firstMember) last (parent_mem lastMember) equal sameFace
      firstPoint firstParent firstDefined lastPoint lastParent lastDefined same

/-- Original parameter injectivity holds under restriction to each actual child. -/
public theorem CellInjective.cut (original : CellInjective position cellFace boxes maps word) :
    CellInjective position (fun child : Cell × Fin 2 => cellFace child.1)
      (fun child => (cuts child.1).child child.2) (fun child => maps child.1) (coordinateCutWord word) := by
  intro child member first last firstInside firstDefined lastInside lastDefined same
  exact original child.1 (parent_mem member) first last
    ((cuts child.1).child_strict_parent child.2 firstInside) firstDefined
    ((cuts child.1).child_strict_parent child.2 lastInside) lastDefined same

end Purelib.Geometry.Surfaces.Atlas
