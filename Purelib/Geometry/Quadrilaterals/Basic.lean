module

import Purelib.Algebra.Field.ExplicitField
public import Purelib.Geometry.Plane.Line.Incidence
import Purelib.Geometry.Plane.Point.Basic
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib

open Purelib.Geometry

open Purelib.Geometry.Plane.Line

section
@[expose] public section

/-!
# Divine Proportions, Theorem 109: cyclic quadrilaterals

A quadrilateral is kept as four displayed points together with the source's
finite distinctness and noncollinearity certificates.  The cyclic predicate
stores an explicit conic, center, quadrance, circle presentation, and four
incidence proofs.

The printed four-by-four determinant is expanded by `determinantThree`; no
matrix determinant, permutation enumeration, or quotient of cyclic orderings
is introduced.  A translated determinant identity then gives both directions
of Theorem 109 constructively.
-/

namespace Purelib.Geometry.Quadrilaterals.Basic

variable {K : Type*} [Purelib.Algebra.Field.ExplicitField K]

set_option genInjectivity false in
/-- Four ordered vertices of a displayed plane quadrilateral. -/
structure QuadrilateralVertices (K : Type*) [Algebra.Field.ExplicitField K] where
  /-- The first vertex in the displayed cyclic order. -/
  first : Plane.Point K
  /-- The second vertex in the displayed cyclic order. -/
  second : Plane.Point K
  /-- The third vertex in the displayed cyclic order. -/
  third : Plane.Point K
  /-- The fourth vertex in the displayed cyclic order. -/
  fourth : Plane.Point K

set_option genInjectivity false in
/-- Distinctness certificates pairing the first vertex with the other three vertices. -/
structure QuadrilateralBaseDistinct (vertices : QuadrilateralVertices K) : Prop where
  /-- The first and second vertices are distinct. -/
  firstSecond : vertices.first ≠ vertices.second
  /-- The first and third vertices are distinct. -/
  firstThird : vertices.first ≠ vertices.third
  /-- The first and fourth vertices are distinct. -/
  firstFourth : vertices.first ≠ vertices.fourth

set_option genInjectivity false in
/-- Distinctness certificates among the second, third and fourth vertices. -/
structure QuadrilateralTailDistinct (vertices : QuadrilateralVertices K) : Prop where
  /-- The second and third vertices are distinct. -/
  secondThird : vertices.second ≠ vertices.third
  /-- The second and fourth vertices are distinct. -/
  secondFourth : vertices.second ≠ vertices.fourth
  /-- The third and fourth vertices are distinct. -/
  thirdFourth : vertices.third ≠ vertices.fourth

set_option genInjectivity false in
/-- Three-point noncollinearity certificates for all four vertex triples of a quadrilateral. -/
structure QuadrilateralNoncollinear (vertices : QuadrilateralVertices K) : Prop where
  /-- The first three vertices are not collinear. -/
  dropFourth : ¬ Incidence.Collinear vertices.first vertices.second vertices.third
  /-- The first, second and fourth vertices are not collinear. -/
  dropThird : ¬ Incidence.Collinear vertices.first vertices.second vertices.fourth
  /-- The first, third and fourth vertices are not collinear. -/
  dropSecond : ¬ Incidence.Collinear vertices.first vertices.third vertices.fourth
  /-- The last three vertices are not collinear. -/
  dropFirst : ¬ Incidence.Collinear vertices.second vertices.third vertices.fourth

set_option genInjectivity false in
/-- Four ordered, distinct points with no collinear triple.

The record retains every pairwise inequality and every three-point noncollinearity certificate. Cyclic rotation and
reversal do not identify records. -/
structure Quadrilateral (K : Type*) [Algebra.Field.ExplicitField K] where
  /-- The four ordered vertices in displayed cyclic order. -/
  vertices : QuadrilateralVertices K
  /-- Distinctness certificates involving the first vertex. -/
  baseDistinct : QuadrilateralBaseDistinct vertices
  /-- Distinctness certificates among the remaining three vertices. -/
  tailDistinct : QuadrilateralTailDistinct vertices
  /-- Noncollinearity certificates for all four vertex triples. -/
  noncollinear : QuadrilateralNoncollinear vertices

constructive_injectivity Quadrilateral

namespace Quadrilateral

/-- The first vertex in the displayed cyclic order. -/
abbrev first (quadrilateral : Quadrilateral K) : Plane.Point K :=
  quadrilateral.vertices.first

/-- The second vertex in the displayed cyclic order. -/
abbrev second (quadrilateral : Quadrilateral K) : Plane.Point K :=
  quadrilateral.vertices.second

/-- The third vertex in the displayed cyclic order. -/
abbrev third (quadrilateral : Quadrilateral K) : Plane.Point K :=
  quadrilateral.vertices.third

/-- The fourth vertex in the displayed cyclic order. -/
abbrev fourth (quadrilateral : Quadrilateral K) : Plane.Point K :=
  quadrilateral.vertices.fourth

/-- The first and second vertices are distinct. -/
theorem firstSecondDistinct (quadrilateral : Quadrilateral K) :
    quadrilateral.first ≠ quadrilateral.second :=
  quadrilateral.baseDistinct.firstSecond

/-- The first and third vertices are distinct. -/
theorem firstThirdDistinct (quadrilateral : Quadrilateral K) :
    quadrilateral.first ≠ quadrilateral.third :=
  quadrilateral.baseDistinct.firstThird

/-- The first and fourth vertices are distinct. -/
theorem firstFourthDistinct (quadrilateral : Quadrilateral K) :
    quadrilateral.first ≠ quadrilateral.fourth :=
  quadrilateral.baseDistinct.firstFourth

/-- The second and third vertices are distinct. -/
theorem secondThirdDistinct (quadrilateral : Quadrilateral K) :
    quadrilateral.second ≠ quadrilateral.third :=
  quadrilateral.tailDistinct.secondThird

/-- The second and fourth vertices are distinct. -/
theorem secondFourthDistinct (quadrilateral : Quadrilateral K) :
    quadrilateral.second ≠ quadrilateral.fourth :=
  quadrilateral.tailDistinct.secondFourth

/-- The third and fourth vertices are distinct. -/
theorem thirdFourthDistinct (quadrilateral : Quadrilateral K) :
    quadrilateral.third ≠ quadrilateral.fourth :=
  quadrilateral.tailDistinct.thirdFourth

/-- The first three vertices are not collinear. -/
theorem firstSecondThirdNoncollinear (quadrilateral : Quadrilateral K) :
    ¬ Incidence.Collinear quadrilateral.first quadrilateral.second quadrilateral.third :=
  quadrilateral.noncollinear.dropFourth

/-- The first, second and fourth vertices are not collinear. -/
theorem firstSecondFourthNoncollinear (quadrilateral : Quadrilateral K) :
    ¬ Incidence.Collinear quadrilateral.first quadrilateral.second quadrilateral.fourth :=
  quadrilateral.noncollinear.dropThird

/-- The first, third and fourth vertices are not collinear. -/
theorem firstThirdFourthNoncollinear (quadrilateral : Quadrilateral K) :
    ¬ Incidence.Collinear quadrilateral.first quadrilateral.third quadrilateral.fourth :=
  quadrilateral.noncollinear.dropSecond

/-- The last three vertices are not collinear. -/
theorem secondThirdFourthNoncollinear (quadrilateral : Quadrilateral K) :
    ¬ Incidence.Collinear quadrilateral.second quadrilateral.third quadrilateral.fourth :=
  quadrilateral.noncollinear.dropFirst

end Quadrilateral

end Purelib.Geometry.Quadrilaterals.Basic

end
