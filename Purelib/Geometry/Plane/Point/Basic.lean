module

public import Purelib.Algebra.Field.ExplicitField
import Init.Prelude
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Algebra.Field (ExplicitField)

open Purelib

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
/-- A Cartesian point is an ordered pair of field elements. -/
@[ext]
structure Point (K : Type*) where
  /-- First Cartesian coordinate. -/ x : K
  /-- Second Cartesian coordinate. -/ y : K
deriving DecidableEq

constructive_injectivity Point

end

end Purelib.Geometry.Plane

end

section

@[expose] public section

namespace Purelib.Curves.Plane.Conic

variable {K : Type*} [ExplicitField K]

section Conic

/-- The distinguished origin on the projective circle. -/
def projectiveCircleOrigin : Geometry.Plane.Point K := ⟨0, 0⟩
end Conic

end Purelib.Curves.Plane.Conic

end

end

section
@[expose] public section

namespace Purelib.Curves.Plane.Conic

variable {K : Type*} [ExplicitField K]

section Conic

/-- The imaginary-axis point `i*lambda`. -/
def imaginaryParameterPoint (parameter : K) :
  Geometry.Plane.Point K :=
  ⟨0, parameter⟩
end Conic

end Purelib.Curves.Plane.Conic

end

section

@[expose] public section

namespace Purelib.Curves.Plane.Conic

variable {K : Type*} [ExplicitField K]

section Conic

/-- The unit circle's displayed center. -/
def unitCircleCenter : Geometry.Plane.Point K := ⟨0, 0⟩
end Conic

end Purelib.Curves.Plane.Conic

end

end

@[expose] public section

namespace Purelib.Geometry.Plane.Point.Basic

variable {K : Type*} [ExplicitField K]

section

/-- The origin `O ≡ [0,0]`. -/
def planeOrigin : Point K := ⟨0, 0⟩

end

end Purelib.Geometry.Plane.Point.Basic

end

@[expose] public section

namespace Purelib.Geometry.Plane.Point.Basic

variable {K : Type*} [ExplicitField K]

section

/-- The reference point `I₁ ≡ [1,0]`. -/
def firstAxisPoint : Point K := ⟨1, 0⟩

/-- The reference point `I₂ ≡ [0,1]`. -/
def secondAxisPoint : Point K := ⟨0, 1⟩

end

end Purelib.Geometry.Plane.Point.Basic

end

public section

namespace Purelib.Geometry.Plane.Point

/-- Read the original point coordinates at their actual finite coordinate index. -/
@[expose] def environment {K : Type*} (point : Point K) (index : Fin 2) : K :=
  if index.val = 0 then point.x else point.y

/-- The original first coordinate is the environment's zero-index reading. -/
theorem environment_zero {K : Type*} (point : Point K) : environment point 0 = point.x := rfl

/-- The original second coordinate is the environment's one-index reading. -/
theorem environment_one {K : Type*} (point : Point K) : environment point 1 = point.y := rfl

end Purelib.Geometry.Plane.Point

end
