module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Path
import Purelib.Tactic.Ring

/-!
# Signed chains of original ordered seam words

Each actual occurrence contributes its original bounded cell with its retained
orientation. Concatenation and reversal preserve those same original cells.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Word

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Surface.Triangulation.Manifold gluing orders}
  {realization : Realization surface inputs} {parameter : Rational}
  {common : CommonParameter realization.bank parameter}

/-- Read the signed coefficient of one same original bounded cell in the actual ordered boundary word. -/
@[expose] def coefficient (index : Fin owner.internalEdges.length) :
    {first last : Fin faceCount} → Word common first last → Int
  | _, _, .nil _ => 0
  | _, _, .cons cell reversed tail =>
      (if cell = index then if reversed then -1 else 1 else 0) + coefficient index tail

/-- Concatenating actual original words adds their same original cell coefficients. -/
theorem coefficient_append (index : Fin owner.internalEdges.length) {first middle last : Fin faceCount}
    (left : Word common first middle) (right : Word common middle last) :
    (left.append right).coefficient index = left.coefficient index + right.coefficient index := by
  induction left with
  | nil face => change right.coefficient index = 0 + right.coefficient index; ring1
  | cons cell reversed tail retained =>
    change (if cell = index then if reversed then -1 else 1 else 0) +
      (tail.append right).coefficient index = _
    rewrite [retained]
    change (if cell = index then if reversed then -1 else 1 else 0) +
      (tail.coefficient index + right.coefficient index) =
      ((if cell = index then if reversed then -1 else 1 else 0) + tail.coefficient index) + right.coefficient index
    ring1

/-- Reversing an actual original word negates each of its same original signed cell coefficients. -/
theorem coefficient_reverse (index : Fin owner.internalEdges.length) {first last : Fin faceCount}
    (word : Word common first last) : word.reverse.coefficient index = -word.coefficient index := by
  induction word with
  | nil face => rfl
  | cons cell reversed tail retained =>
    cases reversed
    · change (tail.reverse.append (.cons cell true (.nil _))).coefficient index = _
      rewrite (config := {transparency := .default}) [coefficient_append, retained]
      dsimp only [coefficient]
      by_cases same : cell = index
      · rewrite [ite_eq_left same, ite_eq_left same]
        change -tail.coefficient index + (-1 + 0) = -(1 + tail.coefficient index)
        ring1
      · rewrite [ite_eq_right same, ite_eq_right same]
        ring1
    · change (tail.reverse.append (.cons cell false (.nil _))).coefficient index = _
      rewrite (config := {transparency := .default}) [coefficient_append, retained]
      dsimp only [coefficient]
      by_cases same : cell = index
      · rewrite [ite_eq_left same, ite_eq_left same]
        change -tail.coefficient index + (1 + 0) = -(-1 + tail.coefficient index)
        ring1
      · rewrite [ite_eq_right same, ite_eq_right same]
        ring1

end Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Word
