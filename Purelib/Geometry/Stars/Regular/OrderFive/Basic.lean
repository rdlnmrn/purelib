module

import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Field.Squares
import Purelib.Geometry.Plane.Line.Basic
import Purelib.Geometry.Plane.Line.Relations
public import Purelib.Geometry.Plane.Reflection.Iteration
import Purelib.Geometry.Plane.Reflection.Line
import Init.Prelude
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib

open Purelib.Algebra.Field

open Purelib.Geometry.Plane

open Purelib.Geometry.Plane.Line

open Purelib.Geometry.Plane.Line.Basic

open Purelib.Geometry.Plane.Reflection

section
@[expose] public section

/-!
# Divine Proportions, Theorem 96: regular stars of order five

The five cyclic reflection equations and all ten nonparallel pairs are stored
as finite data.  The executable reflection iterator is then related to these
displayed representatives using quotient-free line congruence.
-/

namespace Purelib.Geometry.Stars.Regular.OrderFive.Basic

variable {K : Type*} [Purelib.Algebra.Field.ExplicitField K]

set_option genInjectivity false in
/-- The five displayed cyclic lines of a regular star of order five. -/
structure RegularFiveStarLines (K : Type*) [Algebra.Field.ExplicitField K] where
  /-- The displayed line at cyclic index 0. -/
  first : Plane.Line K
  /-- The displayed line at cyclic index 1. -/
  second : Plane.Line K
  /-- The displayed line at cyclic index 2. -/
  third : Plane.Line K
  /-- The displayed line at cyclic index 3. -/
  fourth : Plane.Line K
  /-- The displayed line at cyclic index 4. -/
  fifth : Plane.Line K

namespace RegularFiveStarLines

/-- The displayed line at cyclic index 0. -/
abbrev line₀ (lines : RegularFiveStarLines K) : Plane.Line K := lines.first

/-- The displayed line at cyclic index 1. -/
abbrev line₁ (lines : RegularFiveStarLines K) : Plane.Line K := lines.second

/-- The displayed line at cyclic index 2. -/
abbrev line₂ (lines : RegularFiveStarLines K) : Plane.Line K := lines.third

/-- The displayed line at cyclic index 3. -/
abbrev line₃ (lines : RegularFiveStarLines K) : Plane.Line K := lines.fourth

/-- The displayed line at cyclic index 4. -/
abbrev line₄ (lines : RegularFiveStarLines K) : Plane.Line K := lines.fifth

end RegularFiveStarLines

set_option genInjectivity false in
/-- Non-null direction certificates for the five displayed lines of a regular five-star. -/
structure RegularFiveStarNonNull (lines : RegularFiveStarLines K) : Prop where
  /-- The line at cyclic index 0 has nonzero direction quadrance. -/
  line₀NonNull : ¬ lines.line₀.IsNull
  /-- The line at cyclic index 1 has nonzero direction quadrance. -/
  line₁NonNull : ¬ lines.line₁.IsNull
  /-- The line at cyclic index 2 has nonzero direction quadrance. -/
  line₂NonNull : ¬ lines.line₂.IsNull
  /-- The line at cyclic index 3 has nonzero direction quadrance. -/
  line₃NonNull : ¬ lines.line₃.IsNull
  /-- The line at cyclic index 4 has nonzero direction quadrance. -/
  line₄NonNull : ¬ lines.line₄.IsNull

set_option genInjectivity false in
/-- Nonparallel certificates for pairs involving the line at cyclic index 0. -/
structure RegularFiveStarBaseNonparallel (lines : RegularFiveStarLines K) : Prop where
  /-- The lines at indices 0 and 1 have nonparallel directions. -/
  line₀Line₁Nonparallel : ¬ lines.line₀.Parallel lines.line₁
  /-- The lines at indices 0 and 2 have nonparallel directions. -/
  line₀Line₂Nonparallel : ¬ lines.line₀.Parallel lines.line₂
  /-- The lines at indices 0 and 3 have nonparallel directions. -/
  line₀Line₃Nonparallel : ¬ lines.line₀.Parallel lines.line₃
  /-- The lines at indices 0 and 4 have nonparallel directions. -/
  line₀Line₄Nonparallel : ¬ lines.line₀.Parallel lines.line₄

set_option genInjectivity false in
/-- Nonparallel certificates for the six remaining pairs among indices 1 through 4. -/
structure RegularFiveStarTailNonparallel (lines : RegularFiveStarLines K) : Prop where
  /-- The lines at indices 1 and 2 have nonparallel directions. -/
  line₁Line₂Nonparallel : ¬ lines.line₁.Parallel lines.line₂
  /-- The lines at indices 1 and 3 have nonparallel directions. -/
  line₁Line₃Nonparallel : ¬ lines.line₁.Parallel lines.line₃
  /-- The lines at indices 1 and 4 have nonparallel directions. -/
  line₁Line₄Nonparallel : ¬ lines.line₁.Parallel lines.line₄
  /-- The lines at indices 2 and 3 have nonparallel directions. -/
  line₂Line₃Nonparallel : ¬ lines.line₂.Parallel lines.line₃
  /-- The lines at indices 2 and 4 have nonparallel directions. -/
  line₂Line₄Nonparallel : ¬ lines.line₂.Parallel lines.line₄
  /-- The lines at indices 3 and 4 have nonparallel directions. -/
  line₃Line₄Nonparallel : ¬ lines.line₃.Parallel lines.line₄

set_option genInjectivity false in
/-- The five cyclic reflection equivalences of a regular star of order five. -/
structure RegularFiveStarReflections [DecidableEq K] (lines : RegularFiveStarLines K)
    (nonNull : RegularFiveStarNonNull lines) : Prop where
  /-- Reflecting line 4 in line 0 gives a line equivalent to line 1. -/
  aroundFirst : (Line.reflectLine lines.line₀ lines.line₄ nonNull.line₀NonNull).Equivalent lines.line₁
  /-- Reflecting line 0 in line 1 gives a line equivalent to line 2. -/
  aroundSecond : (Line.reflectLine lines.line₁ lines.line₀ nonNull.line₁NonNull).Equivalent lines.line₂
  /-- Reflecting line 1 in line 2 gives a line equivalent to line 3. -/
  aroundThird : (Line.reflectLine lines.line₂ lines.line₁ nonNull.line₂NonNull).Equivalent lines.line₃
  /-- Reflecting line 2 in line 3 gives a line equivalent to line 4. -/
  aroundFourth : (Line.reflectLine lines.line₃ lines.line₂ nonNull.line₃NonNull).Equivalent lines.line₄
  /-- Reflecting line 3 in line 4 gives a line equivalent to line 0. -/
  aroundFifth : (Line.reflectLine lines.line₄ lines.line₃ nonNull.line₄NonNull).Equivalent lines.line₀

namespace RegularFiveStarReflections

variable [DecidableEq K] {lines : RegularFiveStarLines K} {nonNull : RegularFiveStarNonNull lines}

/-- Reflecting line 4 in line 0 gives a line equivalent to line 1. -/
theorem reflectAround₀ (reflections : RegularFiveStarReflections lines nonNull) :
    (Line.reflectLine lines.line₀ lines.line₄ nonNull.line₀NonNull).Equivalent lines.line₁ :=
  reflections.aroundFirst

/-- Reflecting line 0 in line 1 gives a line equivalent to line 2. -/
theorem reflectAround₁ (reflections : RegularFiveStarReflections lines nonNull) :
    (Line.reflectLine lines.line₁ lines.line₀ nonNull.line₁NonNull).Equivalent lines.line₂ :=
  reflections.aroundSecond

/-- Reflecting line 1 in line 2 gives a line equivalent to line 3. -/
theorem reflectAround₂ (reflections : RegularFiveStarReflections lines nonNull) :
    (Line.reflectLine lines.line₂ lines.line₁ nonNull.line₂NonNull).Equivalent lines.line₃ :=
  reflections.aroundThird

/-- Reflecting line 2 in line 3 gives a line equivalent to line 4. -/
theorem reflectAround₃ (reflections : RegularFiveStarReflections lines nonNull) :
    (Line.reflectLine lines.line₃ lines.line₂ nonNull.line₃NonNull).Equivalent lines.line₄ :=
  reflections.aroundFourth

/-- Reflecting line 3 in line 4 gives a line equivalent to line 0. -/
theorem reflectAround₄ (reflections : RegularFiveStarReflections lines nonNull) :
    (Line.reflectLine lines.line₄ lines.line₃ nonNull.line₄NonNull).Equivalent lines.line₀ :=
  reflections.aroundFifth

end RegularFiveStarReflections

set_option genInjectivity false in
/-- A regular star of order five, with the cyclic indexing written out. -/
structure RegularFiveStar (K : Type*) [Algebra.Field.ExplicitField K] [DecidableEq K] where
  /-- The five displayed cyclic lines of the star. -/
  lines : RegularFiveStarLines K
  /-- Non-nullity certificates for the five displayed lines. -/
  nonNull : RegularFiveStarNonNull lines
  /-- Nonparallel certificates for all pairs containing line 0. -/
  nonparallelBase : RegularFiveStarBaseNonparallel lines
  /-- Nonparallel certificates for all pairs among lines 1 through 4. -/
  nonparallelTail : RegularFiveStarTailNonparallel lines
  /-- Cyclic line-reflection equivalences around the five-star. -/
  reflections : RegularFiveStarReflections lines nonNull

constructive_injectivity RegularFiveStar

namespace RegularFiveStar

variable [DecidableEq K]

/-- The displayed line at cyclic index 0. -/
abbrev line₀ (star : RegularFiveStar K) : Plane.Line K :=
  star.lines.line₀

/-- The displayed line at cyclic index 1. -/
abbrev line₁ (star : RegularFiveStar K) : Plane.Line K :=
  star.lines.line₁

/-- The displayed line at cyclic index 2. -/
abbrev line₂ (star : RegularFiveStar K) : Plane.Line K :=
  star.lines.line₂

/-- The displayed line at cyclic index 3. -/
abbrev line₃ (star : RegularFiveStar K) : Plane.Line K :=
  star.lines.line₃

/-- The displayed line at cyclic index 4. -/
abbrev line₄ (star : RegularFiveStar K) : Plane.Line K :=
  star.lines.line₄

/-- The line at cyclic index 0 has nonzero direction quadrance. -/
theorem line₀NonNull (star : RegularFiveStar K) : ¬ star.line₀.IsNull :=
  star.nonNull.line₀NonNull

/-- The line at cyclic index 1 has nonzero direction quadrance. -/
theorem line₁NonNull (star : RegularFiveStar K) : ¬ star.line₁.IsNull :=
  star.nonNull.line₁NonNull

/-- The line at cyclic index 2 has nonzero direction quadrance. -/
theorem line₂NonNull (star : RegularFiveStar K) : ¬ star.line₂.IsNull :=
  star.nonNull.line₂NonNull

/-- The line at cyclic index 3 has nonzero direction quadrance. -/
theorem line₃NonNull (star : RegularFiveStar K) : ¬ star.line₃.IsNull :=
  star.nonNull.line₃NonNull

/-- The line at cyclic index 4 has nonzero direction quadrance. -/
theorem line₄NonNull (star : RegularFiveStar K) : ¬ star.line₄.IsNull :=
  star.nonNull.line₄NonNull

/-- The lines at indices 0 and 1 have nonparallel directions. -/
theorem line₀Line₁Nonparallel (star : RegularFiveStar K) : ¬ star.line₀.Parallel star.line₁ :=
  star.nonparallelBase.line₀Line₁Nonparallel

/-- The lines at indices 0 and 2 have nonparallel directions. -/
theorem line₀Line₂Nonparallel (star : RegularFiveStar K) : ¬ star.line₀.Parallel star.line₂ :=
  star.nonparallelBase.line₀Line₂Nonparallel

/-- The lines at indices 0 and 3 have nonparallel directions. -/
theorem line₀Line₃Nonparallel (star : RegularFiveStar K) : ¬ star.line₀.Parallel star.line₃ :=
  star.nonparallelBase.line₀Line₃Nonparallel

/-- The lines at indices 0 and 4 have nonparallel directions. -/
theorem line₀Line₄Nonparallel (star : RegularFiveStar K) : ¬ star.line₀.Parallel star.line₄ :=
  star.nonparallelBase.line₀Line₄Nonparallel

/-- The lines at indices 1 and 2 have nonparallel directions. -/
theorem line₁Line₂Nonparallel (star : RegularFiveStar K) : ¬ star.line₁.Parallel star.line₂ :=
  star.nonparallelTail.line₁Line₂Nonparallel

/-- The lines at indices 1 and 3 have nonparallel directions. -/
theorem line₁Line₃Nonparallel (star : RegularFiveStar K) : ¬ star.line₁.Parallel star.line₃ :=
  star.nonparallelTail.line₁Line₃Nonparallel

/-- The lines at indices 1 and 4 have nonparallel directions. -/
theorem line₁Line₄Nonparallel (star : RegularFiveStar K) : ¬ star.line₁.Parallel star.line₄ :=
  star.nonparallelTail.line₁Line₄Nonparallel

/-- The lines at indices 2 and 3 have nonparallel directions. -/
theorem line₂Line₃Nonparallel (star : RegularFiveStar K) : ¬ star.line₂.Parallel star.line₃ :=
  star.nonparallelTail.line₂Line₃Nonparallel

/-- The lines at indices 2 and 4 have nonparallel directions. -/
theorem line₂Line₄Nonparallel (star : RegularFiveStar K) : ¬ star.line₂.Parallel star.line₄ :=
  star.nonparallelTail.line₂Line₄Nonparallel

/-- The lines at indices 3 and 4 have nonparallel directions. -/
theorem line₃Line₄Nonparallel (star : RegularFiveStar K) : ¬ star.line₃.Parallel star.line₄ :=
  star.nonparallelTail.line₃Line₄Nonparallel

/-- Reflecting line 4 in line 0 gives a line equivalent to line 1. -/
theorem reflectAround₀ (star : RegularFiveStar K) :
    (Line.reflectLine star.line₀ star.line₄ star.line₀NonNull).Equivalent star.line₁ :=
  star.reflections.reflectAround₀

/-- Reflecting line 0 in line 1 gives a line equivalent to line 2. -/
theorem reflectAround₁ (star : RegularFiveStar K) :
    (Line.reflectLine star.line₁ star.line₀ star.line₁NonNull).Equivalent star.line₂ :=
  star.reflections.reflectAround₁

/-- Reflecting line 1 in line 2 gives a line equivalent to line 3. -/
theorem reflectAround₂ (star : RegularFiveStar K) :
    (Line.reflectLine star.line₂ star.line₁ star.line₂NonNull).Equivalent star.line₃ :=
  star.reflections.reflectAround₂

/-- Reflecting line 2 in line 3 gives a line equivalent to line 4. -/
theorem reflectAround₃ (star : RegularFiveStar K) :
    (Line.reflectLine star.line₃ star.line₂ star.line₃NonNull).Equivalent star.line₄ :=
  star.reflections.reflectAround₃

/-- Reflecting line 3 in line 4 gives a line equivalent to line 0. -/
theorem reflectAround₄ (star : RegularFiveStar K) :
    (Line.reflectLine star.line₄ star.line₃ star.line₄NonNull).Equivalent star.line₀ :=
  star.reflections.reflectAround₄

/-- The initial adjacent pair for the finite reflection iterator. -/
def initialPair (star :
  RegularFiveStar K) : Iteration.ReflectionPair K where
  previous := star.line₀
  current := star.line₁
  previousNonNull := star.line₀NonNull
  currentNonNull := star.line₁NonNull

/-- The second reflection iterate represents the third displayed star line. -/
theorem lineAtTwo_equivalent (star :
  RegularFiveStar K) :
    (Iteration.reflectionLineAt star.initialPair 2).Equivalent star.line₂ := by
  rw [show (2 : Nat) = 0 + 2 by decide,
    Iteration.reflectionLineAt_succ_succ star.initialPair 0]
  exact star.reflectAround₁

/-- The third reflection iterate represents the fourth displayed star line. -/
theorem lineAtThree_equivalent (star :
  RegularFiveStar K) :
    (Iteration.reflectionLineAt star.initialPair 3).Equivalent star.line₃ := by
  rw [show (3 : Nat) = 1 + 2 by decide,
    Iteration.reflectionLineAt_succ_succ star.initialPair 1]
  have congruent := Line.reflectLine_equivalent_of_equivalent
    (Iteration.reflectionLineAt star.initialPair 2) star.line₂
    (Iteration.reflectionLineAt star.initialPair 1) star.line₁
    (Iteration.reflectionLineAt_nonNull star.initialPair 2) star.line₂NonNull
    star.lineAtTwo_equivalent (Plane.Line.equivalent_refl star.line₁)
  exact Relations.line_equivalent_trans congruent star.reflectAround₂

/-- The fourth reflection iterate represents the fifth displayed star line. -/
theorem lineAtFour_equivalent (star :
  RegularFiveStar K) :
    (Iteration.reflectionLineAt star.initialPair 4).Equivalent star.line₄ := by
  rw [show (4 : Nat) = 2 + 2 by decide,
    Iteration.reflectionLineAt_succ_succ star.initialPair 2]
  have congruent := Line.reflectLine_equivalent_of_equivalent
    (Iteration.reflectionLineAt star.initialPair 3) star.line₃
    (Iteration.reflectionLineAt star.initialPair 2) star.line₂
    (Iteration.reflectionLineAt_nonNull star.initialPair 3) star.line₃NonNull
    star.lineAtThree_equivalent star.lineAtTwo_equivalent
  exact Relations.line_equivalent_trans congruent star.reflectAround₃

/-- The fifth reflection iterate returns to the first displayed star line. -/
theorem lineAtFive_equivalent (star :
  RegularFiveStar K) :
    (Iteration.reflectionLineAt star.initialPair 5).Equivalent star.line₀ := by
  rw [show (5 : Nat) = 3 + 2 by decide,
    Iteration.reflectionLineAt_succ_succ star.initialPair 3]
  have congruent := Line.reflectLine_equivalent_of_equivalent
    (Iteration.reflectionLineAt star.initialPair 4) star.line₄
    (Iteration.reflectionLineAt star.initialPair 3) star.line₃
    (Iteration.reflectionLineAt_nonNull star.initialPair 4) star.line₄NonNull
    star.lineAtFour_equivalent star.lineAtThree_equivalent
  exact Relations.line_equivalent_trans congruent star.reflectAround₄

end RegularFiveStar

/-- The scalar conditions in Theorem 96. -/
def OrderFiveStarParameters : Prop :=
  ∃ root : K, root ≠ 0 ∧ root ^ 2 = 5 ∧ Squares.IsSquare (2 * (5 - root))
end Purelib.Geometry.Stars.Regular.OrderFive.Basic

end
