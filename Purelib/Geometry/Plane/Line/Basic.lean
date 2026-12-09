module

import Purelib.Algebra.Field.ExplicitField
public import Purelib.Geometry.Plane.Point.Basic
import Init.Prelude
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Basic.Nontrivial.Defs
import Purelib.Tactic.Ring
public import Mathlib.Algebra.GroupWithZero.NeZero
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Algebra.Field (ExplicitField)

open Purelib

open Purelib.Curves.Plane.Conic

open Purelib.Geometry

@[expose] public section

/-!
# Divine Proportions, Chapter 3: points, lines, and incidence

Lines are finite coefficient records, not sets of points and not quotients.
`Line.Equivalent` records the three cross-product equations expressing equality
of the ordered proportions.  This follows the source's finite algebra while
keeping every construction executable over both finite fields and the
constructive rationals.
-/

namespace Purelib.Geometry.Plane

variable {K : Type*}

section

set_option genInjectivity false in
/-- A line is a displayed coefficient triple with a nonzero direction pair. The proof field prevents the invalid triple
`⟨0 : 0 : c⟩`. -/
structure Line (K : Type*) [Zero K] where
  /-- The coefficient of the first point coordinate. -/ a : K
  /-- The coefficient of the second point coordinate. -/ b : K
  /-- The constant coefficient of the affine line equation. -/ c : K
  /-- At least one direction coefficient is nonzero. -/ direction_nonzero : a ≠ 0 ∨ b ≠ 0

constructive_injectivity Line

end

namespace Line

variable [CommRing K]

/-- Equality of two displayed ordered proportions, expressed without a quotient or a selected scaling coefficient. -/
def Equivalent (left right : Line K) : Prop :=
  left.a * right.b = right.a * left.b ∧
  left.a * right.c = right.a * left.c ∧
  left.b * right.c = right.b * left.c

/-- Every displayed line is equivalent to itself. -/
theorem equivalent_refl (line : Line K) :
  line.Equivalent line := by
  exact ⟨rfl, rfl, rfl⟩

/-- Equivalence of displayed line coefficient triples is symmetric. -/
theorem equivalent_symm {left right : Line K}
    (equivalent : left.Equivalent right) : right.Equivalent left := by
  rcases equivalent with ⟨first, second, third⟩
  exact ⟨first.symm, second.symm, third.symm⟩

/-- A point lies on a line when it satisfies the displayed linear equation. -/
def Contains (line : Line K) (point :
  Point K) : Prop :=
  line.a * point.x + line.b * point.y + line.c = 0

/-- Two lines are parallel when their direction determinant vanishes. -/
def Parallel (left right : Line K) : Prop :=
  left.a * right.b - right.a * left.b = 0

/-- Two lines are perpendicular when their direction dot product vanishes. -/
def Perpendicular (left right : Line K) : Prop
  :=
  left.a * right.a + left.b * right.b = 0

/-- A line is null when its direction quadrance vanishes. -/
def IsNull (line : Line K) : Prop := line.a ^ 2
  + line.b ^ 2 = 0

/-- Every displayed line is parallel to itself. -/
theorem parallel_refl (line : Line K) :
  line.Parallel line := by
  unfold Parallel
  ring1

/-- Parallelism of displayed lines is symmetric. -/
theorem parallel_symm {left right : Line K}
  (parallel : left.Parallel right) :
    right.Parallel left := by
  unfold Parallel at parallel ⊢
  calc
    right.a * left.b - left.a * right.b =
        -(left.a * right.b - right.a * left.b) := by ring1
    _ = 0 := by rw [parallel]; exact neg_zero

/-- Perpendicularity of displayed lines is symmetric. -/
theorem perpendicular_symm {left right : Line K}
    (perpendicular : left.Perpendicular right) : right.Perpendicular left := by
  unfold Perpendicular at perpendicular ⊢
  calc
    right.a * left.a + right.b * left.b =
        left.a * right.a + left.b * right.b := by ring1
    _ = 0 := perpendicular

end Line

end Purelib.Geometry.Plane

end

section
@[expose] public section

namespace Purelib.Curves.Plane.Conic

variable {K : Type*} [ExplicitField K]

section Conic

/-- The displayed imaginary axis `x=0`. -/
def imaginaryAxis [Nontrivial K] : Geometry.Plane.Line K where
  a := 1
  b := 0
  c := 0
  direction_nonzero := Or.inl one_ne_zero

/-- The point `i*lambda` lies on the imaginary axis. -/
theorem imaginaryAxis_contains_parameter [Nontrivial K]
    (parameter : K) :
    Curves.Plane.Conic.imaginaryAxis.Contains (Conic.imaginaryParameterPoint parameter) := by
  unfold imaginaryAxis Conic.imaginaryParameterPoint Geometry.Plane.Line.Contains
  dsimp only
  ring1
end Conic

end Purelib.Curves.Plane.Conic

end

section
@[expose] public section

namespace Purelib.Geometry.Plane.Line.Basic

section

variable {K : Type*} [ExplicitField K]

/-- The linear expression represented by a displayed line at a point. -/
def lineValue (line : Line K) (point :
  Point K) : K :=
  line.a * point.x + line.b * point.y + line.c
end

end Purelib.Geometry.Plane.Line.Basic

end

section
@[expose] public section

namespace Purelib.Geometry.Plane.Line.Basic

variable {K : Type*} [ExplicitField K]

/-- The dot product of the two displayed line direction coefficient pairs. -/
public def lineDot (first second :
  Line K) : K :=
  first.a * second.a + first.b * second.b

end Purelib.Geometry.Plane.Line.Basic

end

section
@[expose] public section

namespace Purelib.Curves.Plane.Conic

variable {K : Type*} [ExplicitField K]

section Conic

/-- Evaluation of a displayed line's affine polynomial. -/
def lineValue (line : Geometry.Plane.Line K) (point :
  Geometry.Plane.Point K) : K :=
  line.a * point.x + line.b * point.y + line.c
end Conic

end Purelib.Curves.Plane.Conic

end

@[expose] public section

namespace Purelib.Geometry.Plane.Line.Basic

variable {K : Type*} [ExplicitField K]

/-- Direction quadrance of a displayed line. -/
def lineNorm (line : Line K) : K := line.a ^ 2 +
  line.b ^ 2

/-- A displayed line is null exactly when its direction norm is zero. -/
theorem line_isNull_iff_norm_eq_zero (line : Line K)
  :
    line.IsNull ↔ lineNorm line = 0 := Iff.rfl

/-- A non-null line has nonzero direction norm. -/
public theorem lineNorm_ne_zero {line :
  Line K} (nonNull : ¬ line.IsNull) :
    lineNorm line ≠ 0 := nonNull

end Purelib.Geometry.Plane.Line.Basic

end

section
@[expose] public section

namespace Purelib.Geometry.Plane.Line.Basic

variable {K : Type*} [ExplicitField K]

section

/-- The horizontal coordinate axis, displayed by the equation y = 0. -/
def xAxis [Nontrivial K] : Line K where
  a := 0
  b := 1
  c := 0
  direction_nonzero := Or.inr (one_ne_zero : (1 : K) ≠ 0)

end

end Purelib.Geometry.Plane.Line.Basic

end

section
@[expose] public section

namespace Purelib.Geometry.Plane.Line.Basic

variable {K : Type*} [ExplicitField K]

/-- Nonparallel displayed lines have a nonzero direction determinant. -/
public theorem
  determinant_ne_zero_of_not_parallel
    {first second : Line K} (notParallel : ¬ first.Parallel second) :
    first.a * second.b - second.a * first.b ≠ 0 := notParallel

end Purelib.Geometry.Plane.Line.Basic

end
