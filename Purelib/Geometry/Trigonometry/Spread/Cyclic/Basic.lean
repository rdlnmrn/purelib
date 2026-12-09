module

public import Purelib.Geometry.Trigonometry.Spread.Triple
import Purelib.Algebra.Field.ExplicitField
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib

open Purelib.Geometry.Trigonometry.Spread.Triple

section
@[expose] public section

/-!
# Divine Proportions, Theorem 110: cyclic quadrilateral spreads

The six subtended spreads are finite field scalars.  Their four triangle
views are stored as explicit `SpreadTriple` certificates; Theorem 110 is then
exactly two applications of the Two spread triples theorem.

For an actual displayed cyclic quadrilateral on a non-null circle,
`normalizedCyclicSubtendedSpreads` constructs those six scalars as
`Q(A_i,A_j)/(4*K)` and derives every triple certificate from the finite
Subtended spread theorem.  The nonzero circle quadrance is visible because
over a general finite field a null circle can have null chords, for which the
book's spread quotients are not defined.
-/

namespace Purelib.Geometry.Quadrilaterals.Basic.Quadrilateral

variable {K : Type*} [Purelib.Algebra.Field.ExplicitField K]

section

set_option genInjectivity false in
/-- The four side subtended spreads of a cyclic quadrilateral. -/
structure CyclicSideSpreads (K : Type*) where
  /-- The subtended spread associated with the first and second vertices. -/
  firstSide : K
  /-- The subtended spread associated with the second and third vertices. -/
  secondSide : K
  /-- The subtended spread associated with the third and fourth vertices. -/
  thirdSide : K
  /-- The subtended spread associated with the first and fourth vertices. -/
  fourthSide : K

set_option genInjectivity false in
/-- The two diagonal subtended spreads of a cyclic quadrilateral. -/
structure CyclicDiagonalSpreads (K : Type*) where
  /-- The subtended spread associated with the first diagonal. -/
  firstDiagonal : K
  /-- The subtended spread associated with the second diagonal. -/
  secondDiagonal : K

set_option genInjectivity false in
/-- The four spread-triple certificates linking side spreads and diagonal spreads of a cyclic quadrilateral. -/
structure CyclicSpreadTriples (sides : CyclicSideSpreads K) (diagonals : CyclicDiagonalSpreads K) : Prop where
  /-- The first two side spreads and the first diagonal form a spread triple. -/
  firstDiagonalAtFourth : TripleSpread.SpreadTriple sides.firstSide sides.secondSide diagonals.firstDiagonal
  /-- The opposite two side spreads and the first diagonal form a spread triple. -/
  firstDiagonalAtSecond : TripleSpread.SpreadTriple sides.thirdSide sides.fourthSide diagonals.firstDiagonal
  /-- The side spreads at the first vertex and the second diagonal form a spread triple. -/
  secondDiagonalAtThird : TripleSpread.SpreadTriple sides.firstSide sides.fourthSide diagonals.secondDiagonal
  /-- The side spreads at the third vertex and the second diagonal form a spread triple. -/
  secondDiagonalAtFirst : TripleSpread.SpreadTriple sides.secondSide sides.thirdSide diagonals.secondDiagonal

set_option genInjectivity false in
/-- Six subtended spreads with their four triangle-relation certificates.

Each diagonal is retained together with the two spread triples formed by the corresponding pairs of side spreads; the
record uses explicit field scalars throughout. -/
structure CyclicSubtendedSpreads (K : Type*)
  [Algebra.Field.ExplicitField K] where
  /-- The four side subtended spreads. -/
  sides : CyclicSideSpreads K
  /-- The two diagonal subtended spreads. -/
  diagonals : CyclicDiagonalSpreads K
  /-- The four spread-triple certificates for the two diagonals. -/
  triples : CyclicSpreadTriples sides diagonals

constructive_injectivity CyclicSubtendedSpreads

namespace CyclicSubtendedSpreads

/-- The subtended spread associated with the first and second vertices. -/
abbrev r₁₂ (spreads : CyclicSubtendedSpreads K) : K := spreads.sides.firstSide

/-- The subtended spread associated with the second and third vertices. -/
abbrev r₂₃ (spreads : CyclicSubtendedSpreads K) : K := spreads.sides.secondSide

/-- The subtended spread associated with the third and fourth vertices. -/
abbrev r₃₄ (spreads : CyclicSubtendedSpreads K) : K := spreads.sides.thirdSide

/-- The subtended spread associated with the first and fourth vertices. -/
abbrev r₁₄ (spreads : CyclicSubtendedSpreads K) : K := spreads.sides.fourthSide

/-- The subtended spread associated with the first diagonal. -/
abbrev r₁₃ (spreads : CyclicSubtendedSpreads K) : K := spreads.diagonals.firstDiagonal

/-- The subtended spread associated with the second diagonal. -/
abbrev r₂₄ (spreads : CyclicSubtendedSpreads K) : K := spreads.diagonals.secondDiagonal

/-- The first two side spreads and the first diagonal form a spread triple. -/
theorem firstDiagonalAtFourth (spreads : CyclicSubtendedSpreads K) :
    TripleSpread.SpreadTriple spreads.r₁₂ spreads.r₂₃ spreads.r₁₃ :=
  spreads.triples.firstDiagonalAtFourth

/-- The opposite two side spreads and the first diagonal form a spread triple. -/
theorem firstDiagonalAtSecond (spreads : CyclicSubtendedSpreads K) :
    TripleSpread.SpreadTriple spreads.r₃₄ spreads.r₁₄ spreads.r₁₃ :=
  spreads.triples.firstDiagonalAtSecond

/-- The side spreads at the first vertex and the second diagonal form a spread triple. -/
theorem secondDiagonalAtThird (spreads : CyclicSubtendedSpreads K) :
    TripleSpread.SpreadTriple spreads.r₁₂ spreads.r₁₄ spreads.r₂₄ :=
  spreads.triples.secondDiagonalAtThird

/-- The side spreads at the third vertex and the second diagonal form a spread triple. -/
theorem secondDiagonalAtFirst (spreads : CyclicSubtendedSpreads K) :
    TripleSpread.SpreadTriple spreads.r₂₃ spreads.r₃₄ spreads.r₂₄ :=
  spreads.triples.secondDiagonalAtFirst

end CyclicSubtendedSpreads

end

end Purelib.Geometry.Quadrilaterals.Basic.Quadrilateral

end
