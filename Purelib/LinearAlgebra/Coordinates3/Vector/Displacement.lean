module

public import Purelib.LinearAlgebra.Coordinates3.Vector
import Purelib.Tactic.Ring

/-!
# Original endpoint displacements in three coordinates

The displacement retains its actual ordered endpoints. Reversal and consecutive
composition are coordinate identities in the original explicit field.
-/

public section

namespace Purelib.LinearAlgebra.Coordinates3.Vector

open Purelib.Algebra.Field (ExplicitField)

variable {K : Type*} [ExplicitField K]

/-- The coordinate displacement from the original start to the original finish. -/
@[expose] def displacement (start finish : Vector K) : Vector K :=
  ⟨finish.t - start.t, finish.r - start.r, finish.s - start.s⟩

/-- Reversing the same original endpoints negates their actual displacement. -/
theorem displacement_reverse (start finish : Vector K) :
    displacement finish start = neg (displacement start finish) := by
  apply Vector.ext <;> unfold displacement neg <;> ring1

/-- Consecutive actual displacements compose through their same original intermediate endpoint. -/
theorem displacement_compose (first middle last : Vector K) :
    add (displacement first middle) (displacement middle last) = displacement first last := by
  apply Vector.ext <;> unfold displacement add <;> ring1

/-- Reversing actual endpoints preserves their displacement quadrance. -/
theorem quadrance_displacement_comm (start finish : Vector K) :
    (displacement start finish).quadrance = (displacement finish start).quadrance := by
  rewrite [displacement_reverse start finish]
  exact (quadrance_neg (displacement start finish)).symm

end Purelib.LinearAlgebra.Coordinates3.Vector
