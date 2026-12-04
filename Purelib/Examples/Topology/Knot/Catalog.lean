module

public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Closure.Basic

/-!
# Canonical knot and link braid-closure catalog

Lightweight data-only definitions of standard braid generators (`s0`, `s1`, `s2`) and 17
canonical braid closures (`0_1` through `10_{124}`, Hopf links, unlinks, Whitehead link, and
Borromean rings) shared across worked examples and regression suites without pulling in any
invariant modules.
-/

namespace Purelib.Examples.Topology.Knot.Catalog

open Purelib.Topology.Knot.Braid

public section

/-- Construct braid generator `σ_0^s` on `n` strands. -/
@[expose] def s0 {n : Nat} (h : 0 < n - 1) (s : CrossingSign) : Generator n := ⟨⟨0, h⟩, s⟩

/-- Construct braid generator `σ_1^s` on `n` strands. -/
@[expose] def s1 {n : Nat} (h : 1 < n - 1) (s : CrossingSign) : Generator n := ⟨⟨1, h⟩, s⟩

/-- Construct braid generator `σ_2^s` on `n` strands. -/
@[expose] def s2 {n : Nat} (h : 2 < n - 1) (s : CrossingSign) : Generator n := ⟨⟨2, h⟩, s⟩

/-- Unknot `0_1`. -/
@[expose] def unknot : Closure := ⟨1, []⟩

/-- Right-handed trefoil `3_1 = T(2, 3)`. -/
@[expose] def rightTrefoil : Closure := ⟨2, List.replicate 3 (s0 (by decide) .positive)⟩

/-- Left-handed trefoil `3_1*`. -/
@[expose] def leftTrefoil : Closure := ⟨2, List.replicate 3 (s0 (by decide) .negative)⟩

/-- Figure-eight knot `4_1`. -/
@[expose] def figureEight : Closure :=
  ⟨3, [s0 (by decide) .positive, s1 (by decide) .negative,
       s0 (by decide) .positive, s1 (by decide) .negative]⟩

/-- Cinquefoil torus knot `5_1 = T(2, 5)`. -/
@[expose] def cinquefoil : Closure := ⟨2, List.replicate 5 (s0 (by decide) .positive)⟩

/-- Three-twist knot `5_2`. -/
@[expose] def knot5_2 : Closure :=
  ⟨3, [s0 (by decide) .positive, s0 (by decide) .positive, s0 (by decide) .positive,
       s1 (by decide) .positive, s0 (by decide) .negative, s1 (by decide) .positive]⟩

/-- Prime knot `6_2`. -/
@[expose] def knot6_2 : Closure :=
  ⟨3, [s0 (by decide) .positive, s0 (by decide) .positive, s0 (by decide) .positive,
       s1 (by decide) .negative, s0 (by decide) .positive, s1 (by decide) .negative]⟩

/-- Amphicheiral knot `6_3`. -/
@[expose] def knot6_3 : Closure :=
  ⟨3, [s0 (by decide) .positive, s0 (by decide) .positive, s1 (by decide) .negative,
       s0 (by decide) .positive, s1 (by decide) .negative, s1 (by decide) .negative]⟩

/-- Torus knot `7_1 = T(2, 7)`. -/
@[expose] def knot7_1 : Closure := ⟨2, List.replicate 7 (s0 (by decide) .positive)⟩

/-- Non-alternating torus knot `8_{19} = T(3, 4)`. -/
@[expose] def torus34 : Closure :=
  ⟨3, [s0 (by decide) .positive, s1 (by decide) .positive,
       s0 (by decide) .positive, s1 (by decide) .positive,
       s0 (by decide) .positive, s1 (by decide) .positive,
       s0 (by decide) .positive, s1 (by decide) .positive]⟩

/-- Determinant-1 Poincaré torus knot `10_{124} = T(3, 5)`. -/
@[expose] def torus35 : Closure :=
  ⟨3, [s0 (by decide) .positive, s1 (by decide) .positive,
       s0 (by decide) .positive, s1 (by decide) .positive,
       s0 (by decide) .positive, s1 (by decide) .positive,
       s0 (by decide) .positive, s1 (by decide) .positive,
       s0 (by decide) .positive, s1 (by decide) .positive]⟩

/-- 2-component unlink. -/
@[expose] def unlink2 : Closure := ⟨2, []⟩

/-- 3-component unlink. -/
@[expose] def unlink3 : Closure := ⟨3, []⟩

/-- Positive Hopf link `L2a1+`. -/
@[expose] def hopfPos : Closure := ⟨2, List.replicate 2 (s0 (by decide) .positive)⟩

/-- Negative Hopf link `L2a1-`. -/
@[expose] def hopfNeg : Closure := ⟨2, List.replicate 2 (s0 (by decide) .negative)⟩

/-- Whitehead link `L5a1`. -/
@[expose] def whitehead : Closure :=
  ⟨3, [s0 (by decide) .positive, s1 (by decide) .negative, s0 (by decide) .positive,
       s1 (by decide) .negative, s1 (by decide) .negative]⟩

/-- Borromean rings `L6a4`. -/
@[expose] def borromean : Closure :=
  ⟨3, [s0 (by decide) .positive, s1 (by decide) .negative,
       s0 (by decide) .positive, s1 (by decide) .negative,
       s0 (by decide) .positive, s1 (by decide) .negative]⟩

end

end Purelib.Examples.Topology.Knot.Catalog
