module

import Purelib.Geometry.Surfaces.Atlas.Partition
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Cast

/-! Exact signed occurrences for a reflected square and a collapsed square. -/

namespace TestPurelib.Geometry.AtlasSignedPartition

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Sign
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The original physical placement is the identity on the single face. -/
private def position (_ : Fin 1) (point : Point Rational) := point

/-- The single original cell belongs to the single original face. -/
private def cellFace (_ : Unit) : Fin 1 := 0

/-- The original parameter box is the proper unit square. -/
private def boxes (_ : Unit) : Box := Box.unit

/-- The original word contains the original cell once. -/
private def word : List Unit := [()]

/-- Reflection across the diagonal swaps the two rational coordinates. -/
private def reflection : RationalMap := ⟨RationalFunction.coordinate 1, RationalFunction.coordinate 0⟩

/-- The rank-one map collapses the second coordinate to zero. -/
private def collapse : RationalMap := ⟨RationalFunction.coordinate 0, RationalFunction.constant 0⟩

/-- The retained parameter is an interior point of the original square. -/
private def center : Point Rational := ⟨1 / 2, 1 / 2⟩

/-- The original rational square has two nonzero side lengths. -/
private theorem proper : Box.unit.Proper := ⟨by decide, by decide⟩

/-- The reflection reads the swapped original coordinates at every parameter. -/
private theorem reflection_eval (point : Point Rational) : reflection.eval point = ⟨point.y, point.x⟩ := by
  apply Point.ext
  · exact (RationalFunction.eval_coordinate _ _).trans (Point.environment_one point)
  · exact (RationalFunction.eval_coordinate _ _).trans (Point.environment_zero point)

/-- The reflected center is saved with its actual original cell and parameter. -/
private def reflected : CellPreimage position cellFace boxes (fun _ => reflection) word 0 center :=
  ⟨(), center, List.Mem.head _, rfl, by decide, by decide, by decide⟩

/-- The collapsed center is saved with its actual original cell and parameter. -/
private def collapsed : CellPreimage position cellFace boxes (fun _ => collapse) word 0 ⟨1 / 2, 0⟩ :=
  ⟨(), center, List.Mem.head _, rfl, by decide, by decide, by decide⟩

/-- The one-cell word is duplicate-free. -/
private theorem unique : word.Nodup := by decide

/-- Distinct cells cannot occur in the one-cell original word. -/
private theorem disjoint : CellDisjoint position cellFace boxes (fun _ => reflection) word := by
  intro first _ last _ different
  exact False.elim (different (Subsingleton.elim first last))

/-- Distinct faces cannot occur in the one-face original atlas. -/
private theorem facesDisjoint : CellFacesDisjoint position cellFace boxes (fun _ => reflection) word := by
  intro first _ last _ different
  exact False.elim (different rfl)

/-- Swapping coordinates is injective on the actual original square. -/
private theorem injective : CellInjective position cellFace boxes (fun _ => reflection) word := by
  intro cell member first last firstInside firstDefined lastInside lastDefined same
  change reflection.eval first = reflection.eval last at same
  rw [reflection_eval, reflection_eval] at same
  apply Point.ext
  · exact congrArg Point.y same
  · exact congrArg Point.x same

/-- No boundary parameter maps to the interior center under the reflection. -/
private theorem regular : ∀ face, ¬ CellBoundary position cellFace boxes (fun _ => reflection) word face center := by
  intro face ⟨saved, outside⟩
  have image := saved.image_eq
  change reflection.eval saved.2.val = center at image
  rw [reflection_eval] at image
  have pointEq : saved.2.val = center := by
    apply Point.ext
    · exact congrArg Point.y image
    · exact congrArg Point.x image
  apply outside
  change Box.unit.StrictContains ⟨saved.2.val.x, saved.2.val.y⟩
  rw [pointEq]
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- The actual retained reflection determinant is negative one. -/
private theorem reflection_determinant :
    ((RationalMap.Expressions.ofMap reflection).determinant.eval (Point.environment center)) = -1 := by
  decide

/-- The global original-cell classification yields signed multiplicity negative one. -/
example : reflected.signedOccurrenceCount (fun _ => RationalMap.Expressions.ofMap reflection) = -1 := by
  have signed := reflected.global_multiplicity_sign (fun _ => RationalMap.Expressions.ofMap reflection)
    disjoint facesDisjoint injective regular unique
  apply signed.2.2.trans
  change Basic.sign ((RationalMap.Expressions.ofMap reflection).determinant.eval
    (Point.environment center)) = -1
  rw [reflection_determinant]
  decide

/-- Two distinct closed-square parameters have the same actual collapsed image. -/
example : Box.unit.Contains ⟨0, 0⟩ ∧ Box.unit.Contains ⟨0, 1⟩ ∧
    (⟨0, 0⟩ : Point Rational) ≠ ⟨0, 1⟩ ∧ collapse.eval ⟨0, 0⟩ = collapse.eval ⟨0, 1⟩ := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- The rank-deficient map has zero actual retained determinant at its saved parameter. -/
private theorem collapse_determinant :
    ((RationalMap.Expressions.ofMap collapse).determinant.eval (Point.environment center)) = 0 := by
  decide

/-- The actual collapsed saved preimage has zero signed occurrence count. -/
example : collapsed.signedOccurrenceCount (fun _ => RationalMap.Expressions.ofMap collapse) = 0 :=
  collapsed.signedOccurrenceCount_zero _ collapse_determinant

end TestPurelib.Geometry.AtlasSignedPartition
