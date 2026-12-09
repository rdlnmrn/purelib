module

import Purelib.RootIsolation.Power.Unit.Chain.Vertices

import Purelib.Data.List.Membership
import Purelib.Data.List.Map

import Purelib.Data.List.Append
import Purelib.Data.List.OfFn.Reverse
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Rational.Polygon.Chain.Edges
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Nat.Positive
import Purelib.Geometry.Gaussian.UnitCircle.Quarter
import Purelib.Geometry.Gaussian.UnitCircle.Stereographic
import Purelib.RootIsolation.Power.Unit.Chain.Basic
public import Purelib.RootIsolation.Power.Unit.Chain.Rotation
import Purelib.RootIsolation.Power.Unit.Circuit.Clearance
public import Purelib.RootIsolation.Power.Unit.Circuit.Join
import Purelib.RootIsolation.Power.Unit.Circuit.Point
import Purelib.RootIsolation.Power.Unit.Circuit.Product
import Purelib.RootIsolation.Power.Unit.Circuit.Subdivision
public import Purelib.RootIsolation.Power.Unit.Circuit.Vertex
import Purelib.RootIsolation.Power.Unit.Move.Budget
import Mathlib.Algebra.Ring.Defs
import Mathlib.Order.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Gaussian.UnitCircle.Basic
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Geometry.Gaussian.UnitCircle

open Purelib.Data

open Purelib

open Purelib.RootIsolation

section
public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Circuit.Chain

open Purelib.Data.Gaussian

/-- Join the first and second quarter endpoints using their exact equality of unit values. -/
@[expose] def unitCircuitFirstSecondJoin (degree : Data.Nat.Positive.RootDegree)
    (degreeAtLeastTwo : 2 ≤ degree.value) :
    Chain.Basic.UnitChain degree degreeAtLeastTwo
      (Vertex.unitCircuitVertex .first degree degreeAtLeastTwo
        (Subdivision.unitCircuitStepCount degree degreeAtLeastTwo))
      (Vertex.unitCircuitVertex .second degree degreeAtLeastTwo 0) :=
  Chain.Basic.UnitChain.equalValue (Join.unitCircuitQuarters_join degree
    degreeAtLeastTwo).1
end Purelib.RootIsolation.Power.Unit.Circuit.Chain

end

section
public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Circuit.Chain

open Purelib.Data.Gaussian

/-- Close the fourth quarter back to the first using their exact equality of unit values. -/
@[expose] def unitCircuitFourthFirstJoin (degree : Data.Nat.Positive.RootDegree)
    (degreeAtLeastTwo : 2 ≤ degree.value) :
    Chain.Basic.UnitChain degree degreeAtLeastTwo
      (Vertex.unitCircuitVertex .fourth degree degreeAtLeastTwo
        (Subdivision.unitCircuitStepCount degree degreeAtLeastTwo))
      (Vertex.unitCircuitVertex .first degree degreeAtLeastTwo 0) :=
  Chain.Basic.UnitChain.equalValue (Join.unitCircuitQuarters_join degree
    degreeAtLeastTwo).2.2.2
end Purelib.RootIsolation.Power.Unit.Circuit.Chain

end

section
public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Circuit.Chain

open Purelib.Data.Gaussian

/-- Join the second and third quarter endpoints using their exact equality of unit values. -/
@[expose] def unitCircuitSecondThirdJoin (degree : Data.Nat.Positive.RootDegree)
    (degreeAtLeastTwo : 2 ≤ degree.value) :
    Chain.Basic.UnitChain degree degreeAtLeastTwo
      (Vertex.unitCircuitVertex .second degree degreeAtLeastTwo
        (Subdivision.unitCircuitStepCount degree degreeAtLeastTwo))
      (Vertex.unitCircuitVertex .third degree degreeAtLeastTwo 0) :=
  Chain.Basic.UnitChain.equalValue (Join.unitCircuitQuarters_join degree
    degreeAtLeastTwo).2.1
end Purelib.RootIsolation.Power.Unit.Circuit.Chain

end

section
public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Circuit.Chain

open Purelib.Data.Gaussian

/-- Join the third and fourth quarter endpoints using their exact equality of unit values. -/
@[expose] def unitCircuitThirdFourthJoin (degree : Data.Nat.Positive.RootDegree)
    (degreeAtLeastTwo : 2 ≤ degree.value) :
    Chain.Basic.UnitChain degree degreeAtLeastTwo
      (Vertex.unitCircuitVertex .third degree degreeAtLeastTwo
        (Subdivision.unitCircuitStepCount degree degreeAtLeastTwo))
      (Vertex.unitCircuitVertex .fourth degree degreeAtLeastTwo 0) :=
  Chain.Basic.UnitChain.equalValue (Join.unitCircuitQuarters_join degree
    degreeAtLeastTwo).2.2.1
end Purelib.RootIsolation.Power.Unit.Circuit.Chain

end

section
public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Circuit.Chain

open Purelib.Data.Gaussian

/-- The last subdivided vertex has the exact terminal stereographic quarter value. -/
theorem unitCircuitVertex_last_value
    (quarter : Quarter.UnitCircuitQuarter) (degree : Data.Nat.Positive.RootDegree)
    (degreeAtLeastTwo : 2 ≤ degree.value) :
    (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo
      (Subdivision.unitCircuitStepCount degree degreeAtLeastTwo)).value =
      Quarter.unitCircuitMultiplier quarter * ⟨0, 1⟩ := by
  simp only [-eq_self, -iff_self, Vertex.unitCircuitVertex,
    Point.unitCircuitPoint,
    Subdivision.unitCircuitParameter_last,
      Stereographic.unitQuarterPoint_one]
  rfl
end Purelib.RootIsolation.Power.Unit.Circuit.Chain

end

section
public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Circuit.Chain

open Purelib.Data.Gaussian

/-- The first subdivided vertex has the exact initial stereographic quarter value. -/
theorem unitCircuitVertex_zero_value
    (quarter : Quarter.UnitCircuitQuarter) (degree : Data.Nat.Positive.RootDegree)
    (degreeAtLeastTwo : 2 ≤ degree.value) :
    (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo 0).value =
      Quarter.unitCircuitMultiplier quarter := by
  simp only [-eq_self, -iff_self, Vertex.unitCircuitVertex,
    Point.unitCircuitPoint,
    Subdivision.unitCircuitParameter_zero,
      Stereographic.unitQuarterPoint_zero,
    Basic.mul_one]
  rfl
end Purelib.RootIsolation.Power.Unit.Circuit.Chain

end

section
public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Circuit.Chain

open Purelib.Data.Gaussian

/-- Recursively construct the retained suffix of subdivided quarter moves from the supplied bounded start index. -/
@[expose] def unitQuarterChainFrom (quarter : Quarter.UnitCircuitQuarter)
    (degree : Data.Nat.Positive.RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (start : Nat) : (count : Nat) →
    Chain.Basic.UnitChain degree degreeAtLeastTwo
      (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo start)
      (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo (start + count))
  | 0 => by
      simpa only [-eq_self, -iff_self, Nat.add_zero] using
        (Chain.Basic.UnitChain.nil
          (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo start))
  | count + 1 => by
      let step : Move.Budget.UnitMoveSmall
          (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo start).unit
          (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo (start + 1)).unit
          degree degreeAtLeastTwo :=
        ⟨Point.unitCircuitSubdivision_small quarter degree degreeAtLeastTwo start,
          (Point.unitCircuitSubdivision_liftMargin quarter degree degreeAtLeastTwo
            start).le⟩
      let tail : Chain.Basic.UnitChain degree degreeAtLeastTwo
          (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo (start + 1))
          (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo
            (start + 1 + count)) :=
        Chain.unitQuarterChainFrom quarter degree degreeAtLeastTwo (start + 1)
          count
      let raw : Chain.Basic.UnitChain degree degreeAtLeastTwo
          (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo start)
          (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo
            (start + 1 + count)) :=
        Chain.Basic.UnitChain.cons step tail
      have endpoint : start + 1 + count = start + (count + 1) := by omega
      exact Chain.Basic.UnitChain.castFinish
        (congrArg
          (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo) endpoint) raw
end Purelib.RootIsolation.Power.Unit.Circuit.Chain

end

section
public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Circuit.Chain

open Purelib.Data.Gaussian

/-- Construct the complete quarter chain from the retained finite subdivision and its original move bounds. -/
@[expose] def unitQuarterChain (quarter : Quarter.UnitCircuitQuarter) (degree :
  Data.Nat.Positive.RootDegree)
    (degreeAtLeastTwo : 2 ≤ degree.value) :
    Chain.Basic.UnitChain degree degreeAtLeastTwo
      (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo 0)
      (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo
        (Subdivision.unitCircuitStepCount degree degreeAtLeastTwo)) :=
  Chain.Basic.UnitChain.castFinish
    (congrArg (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo)
      (Nat.zero_add (Subdivision.unitCircuitStepCount degree degreeAtLeastTwo)))
    (unitQuarterChainFrom quarter degree degreeAtLeastTwo 0
      (Subdivision.unitCircuitStepCount degree degreeAtLeastTwo))
end Purelib.RootIsolation.Power.Unit.Circuit.Chain

end

section
public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Circuit.Chain

open Purelib.Data.Gaussian

/-- Four explicitly subdivided rational quarter-arcs, joined into one closed
positive unit-parameter circuit. -/
@[expose] def unitCircuitChain (degree : Data.Nat.Positive.RootDegree)
    (degreeAtLeastTwo : 2 ≤ degree.value) :
    Chain.Basic.UnitChain degree degreeAtLeastTwo
      (Vertex.unitCircuitVertex .first degree degreeAtLeastTwo 0)
      (Vertex.unitCircuitVertex .first degree degreeAtLeastTwo 0) :=
  (((((((unitQuarterChain .first degree degreeAtLeastTwo).append
      (unitCircuitFirstSecondJoin degree degreeAtLeastTwo)).append
      (unitQuarterChain .second degree degreeAtLeastTwo)).append
      (unitCircuitSecondThirdJoin degree degreeAtLeastTwo)).append
      (unitQuarterChain .third degree degreeAtLeastTwo)).append
      (unitCircuitThirdFourthJoin degree degreeAtLeastTwo)).append
      (unitQuarterChain .fourth degree degreeAtLeastTwo)).append
      (unitCircuitFourthFirstJoin degree degreeAtLeastTwo)
end Purelib.RootIsolation.Power.Unit.Circuit.Chain

end

section
public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Circuit.Chain

open Purelib.Data.Gaussian

/-- Every edge of the retained quarter suffix satisfies its original half-plane and product formulas. -/
private theorem unitQuarterChainFrom_rotationFormulas
    (quarter : Quarter.UnitCircuitQuarter) (degree : Data.Nat.Positive.RootDegree)
    (degreeAtLeastTwo : 2 ≤ degree.value) (start : Nat) :
    ∀ (count : Nat),
      start + count ≤ Subdivision.unitCircuitStepCount degree degreeAtLeastTwo →
      Chain.Basic.UnitChain.RotationFormulas quarter
        (unitQuarterChainFrom quarter degree degreeAtLeastTwo start count)
  | 0, _ => by
      have chainEq :
          unitQuarterChainFrom quarter degree degreeAtLeastTwo start 0 =
            Chain.Basic.UnitChain.nil
              (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo start) := by
        rfl
      rw [chainEq]
      exact Chain.Rotation.UnitChain.RotationFormulas.nil
        (degree := degree) (degreeAtLeastTwo := degreeAtLeastTwo) quarter
        (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo start)
  | count + 1, bound => by
      have edgeBound : start <
          Subdivision.unitCircuitStepCount degree degreeAtLeastTwo := by omega
      have tailBound : start + 1 + count ≤
          Subdivision.unitCircuitStepCount degree degreeAtLeastTwo := by omega
      let step : Move.Budget.UnitMoveSmall
          (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo start).unit
          (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo (start + 1)).unit
          degree degreeAtLeastTwo :=
        ⟨Point.unitCircuitSubdivision_small quarter degree degreeAtLeastTwo start,
          (Point.unitCircuitSubdivision_liftMargin quarter degree degreeAtLeastTwo
            start).le⟩
      let tail : Chain.Basic.UnitChain degree degreeAtLeastTwo
          (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo (start + 1))
          (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo
            (start + 1 + count)) :=
        unitQuarterChainFrom quarter degree degreeAtLeastTwo (start + 1) count
      have tailFormulas : Chain.Basic.UnitChain.RotationFormulas quarter tail := by
        exact Chain.unitQuarterChainFrom_rotationFormulas quarter degree
          degreeAtLeastTwo (start + 1) count tailBound
      have edgeHalfPlane := Clearance.unitCircuitRotatedEdgeHalfPlaneFormula quarter
        degree degreeAtLeastTwo edgeBound
      have edgeProduct := Product.unitCircuitEdgeProductFormula quarter degree
        degreeAtLeastTwo edgeBound
      let raw : Chain.Basic.UnitChain degree degreeAtLeastTwo
          (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo start)
          (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo
            (start + 1 + count)) :=
        Chain.Basic.UnitChain.cons step tail
      have rawFormulas : Chain.Basic.UnitChain.RotationFormulas quarter raw := by
        exact Chain.Rotation.UnitChain.RotationFormulas.cons quarter edgeHalfPlane edgeProduct
          tailFormulas
      have endpoint : start + 1 + count = start + (count + 1) := by omega
      have castFormulas := Chain.Rotation.UnitChain.RotationFormulas.castFinish quarter
        (congrArg (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo) endpoint)
        rawFormulas
      simpa only [-eq_self, -iff_self, unitQuarterChainFrom, step, tail, raw] using
        castFormulas
end Purelib.RootIsolation.Power.Unit.Circuit.Chain

end

section
public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Power.Unit.Circuit.Chain

open Purelib.Data.Gaussian

/-- The complete retained quarter chain satisfies its original half-plane and product formulas. -/
theorem unitQuarterChain_rotationFormulas
    (quarter : Quarter.UnitCircuitQuarter) (degree : Data.Nat.Positive.RootDegree)
    (degreeAtLeastTwo : 2 ≤ degree.value) :
    Chain.Basic.UnitChain.RotationFormulas quarter
      (unitQuarterChain quarter degree degreeAtLeastTwo) := by
  exact Chain.Rotation.UnitChain.RotationFormulas.castFinish quarter
    (congrArg (Vertex.unitCircuitVertex quarter degree degreeAtLeastTwo)
      (Nat.zero_add (Subdivision.unitCircuitStepCount degree degreeAtLeastTwo)))
    (unitQuarterChainFrom_rotationFormulas quarter degree degreeAtLeastTwo 0
      (Subdivision.unitCircuitStepCount degree degreeAtLeastTwo) (by omega))
open Purelib.Geometry.Rational
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)

/-- The actual original quarter suffix enumerates consecutive unit-circuit edges at its retained start and count.

Only the current constructor and its finish-index cast are read. The
same original tail supplies the next finite table; scalar index
equalities identify its successor entries without equating functions.
-/
theorem unitQuarterChainFrom_edges (quarter : Quarter.UnitCircuitQuarter)
    (degree : Nat.Positive.RootDegree) (two : 2 ≤ degree.value) (start : Nat) :
    ∀ count : Nat,
      Polygon.Chain.edges (Vertex.unitCircuitVertex quarter degree two start).value
        (unitQuarterChainFrom quarter degree two start count).vertices =
          List.ofFn (fun index : Fin count =>
            ((Vertex.unitCircuitVertex quarter degree two (start + index.val)).value,
              (Vertex.unitCircuitVertex quarter degree two (start + index.val + 1)).value))
  | 0 => by
      change [] = _
      exact List.ofFn_zero.symm
  | count + 1 => by
      let step : Move.Budget.UnitMoveSmall
          (Vertex.unitCircuitVertex quarter degree two start).unit
          (Vertex.unitCircuitVertex quarter degree two (start + 1)).unit degree two :=
        ⟨Point.unitCircuitSubdivision_small quarter degree two start,
          (Point.unitCircuitSubdivision_liftMargin quarter degree two start).le⟩
      let tail := unitQuarterChainFrom quarter degree two (start + 1) count
      let raw : Chain.Basic.UnitChain degree two
          (Vertex.unitCircuitVertex quarter degree two start)
          (Vertex.unitCircuitVertex quarter degree two (start + 1 + count)) :=
        .cons step tail
      have endpoint : start + 1 + count = start + (count + 1) := by omega0
      have current : Polygon.Chain.edges (Vertex.unitCircuitVertex quarter degree two start).value
          (unitQuarterChainFrom quarter degree two start (count + 1)).vertices =
          ((Vertex.unitCircuitVertex quarter degree two start).value,
            (Vertex.unitCircuitVertex quarter degree two (start + 1)).value) ::
              Polygon.Chain.edges (Vertex.unitCircuitVertex quarter degree two (start + 1)).value tail.vertices :=
        congrArg (Polygon.Chain.edges (Vertex.unitCircuitVertex quarter degree two start).value)
          (Chain.Basic.UnitChain.vertices_castFinish
            (congrArg (Vertex.unitCircuitVertex quarter degree two) endpoint) raw)
      have shifted := OfFn.Basic.ofFn_congr (fun index : Fin count => by
        have firstIndex : start + 1 + index.val = start + index.succ.val := by
          change start + 1 + index.val = start + (index.val + 1)
          omega0
        have lastIndex : start + 1 + index.val + 1 = start + index.succ.val + 1 :=
          congrArg (fun value => value + 1) firstIndex
        exact congrArg₂ Prod.mk
          (congrArg (fun value => (Vertex.unitCircuitVertex quarter degree two value).value) firstIndex)
          (congrArg (fun value => (Vertex.unitCircuitVertex quarter degree two value).value) lastIndex))
      have remainder := (unitQuarterChainFrom_edges quarter degree two (start + 1) count).trans shifted
      exact (current.trans (congrArg (List.cons
        ((Vertex.unitCircuitVertex quarter degree two start).value,
          (Vertex.unitCircuitVertex quarter degree two (start + 1)).value)) remainder)).trans
            (OfFn.Basic.ofFn_succ (function := fun index : Fin (count + 1) =>
              ((Vertex.unitCircuitVertex quarter degree two (start + index.val)).value,
                (Vertex.unitCircuitVertex quarter degree two (start + index.val + 1)).value))).symm

/-- The complete retained quarter uses exactly its original N consecutive unit-circuit edge occurrences. -/
theorem unitQuarterChain_edges (quarter : Quarter.UnitCircuitQuarter)
    (degree : Nat.Positive.RootDegree) (two : 2 ≤ degree.value) :
    Polygon.Chain.edges (Vertex.unitCircuitVertex quarter degree two 0).value
      (unitQuarterChain quarter degree two).vertices =
        List.ofFn (fun index : Fin (Subdivision.unitCircuitStepCount degree two) =>
          ((Vertex.unitCircuitVertex quarter degree two index.val).value,
            (Vertex.unitCircuitVertex quarter degree two (index.val + 1)).value)) := by
  let count := Subdivision.unitCircuitStepCount degree two
  have cast := congrArg (Polygon.Chain.edges (Vertex.unitCircuitVertex quarter degree two 0).value)
    (Chain.Basic.UnitChain.vertices_castFinish
      (congrArg (Vertex.unitCircuitVertex quarter degree two) (Nat.zero_add count))
      (unitQuarterChainFrom quarter degree two 0 count))
  have entries := OfFn.Basic.ofFn_congr (fun index : Fin count =>
    congrArg₂ Prod.mk
      (congrArg (fun value => (Vertex.unitCircuitVertex quarter degree two value).value) (Nat.zero_add index.val))
      (congrArg (fun value => (Vertex.unitCircuitVertex quarter degree two value).value)
        (congrArg (fun value => value + 1) (Nat.zero_add index.val))))
  exact cast.trans ((unitQuarterChainFrom_edges quarter degree two 0 count).trans entries)

/-- Reversing the same retained quarter reads the complementary original N indices in their actual order. -/
theorem unitQuarterChain_edges_reverse (quarter : Quarter.UnitCircuitQuarter)
    (degree : Nat.Positive.RootDegree) (two : 2 ≤ degree.value) :
    (Polygon.Chain.edges (Vertex.unitCircuitVertex quarter degree two 0).value
      (unitQuarterChain quarter degree two).vertices).reverse.map Prod.swap =
        List.ofFn (fun index : Fin (Subdivision.unitCircuitStepCount degree two) =>
          ((Vertex.unitCircuitVertex quarter degree two
              (Subdivision.unitCircuitStepCount degree two - index.val)).value,
            (Vertex.unitCircuitVertex quarter degree two
              (Subdivision.unitCircuitStepCount degree two - (index.val + 1))).value)) := by
  let count := Subdivision.unitCircuitStepCount degree two
  let reading (index : Fin count) :=
    ((Vertex.unitCircuitVertex quarter degree two index.val).value,
      (Vertex.unitCircuitVertex quarter degree two (index.val + 1)).value)
  have original := congrArg (fun values : List (Canonical × Canonical) =>
    values.reverse.map Prod.swap) (unitQuarterChain_edges quarter degree two)
  have reversed := congrArg (List.map Prod.swap) (OfFn.reverse_ofFn reading)
  have mapped := OfFn.Basic.map_ofFn
    (function := fun index : Fin count => reading index.rev) (transform := Prod.swap)
  have entries := OfFn.Basic.ofFn_congr (fun index : Fin count => by
    have firstIndex : index.rev.val + 1 = count - index.val := by
      have bound := index.isLt
      change count - (index.val + 1) + 1 = count - index.val
      omega0
    have lastIndex : index.rev.val = count - (index.val + 1) := rfl
    exact congrArg₂ Prod.mk
      (congrArg (fun value => (Vertex.unitCircuitVertex quarter degree two value).value) firstIndex)
      (congrArg (fun value => (Vertex.unitCircuitVertex quarter degree two value).value) lastIndex))
  exact original.trans (reversed.trans (mapped.trans entries))

/-- The original circuit keeps all four quarter words and the four genuine equal-value join occurrences.

The displayed list is the original eight-chain composition order. Each
join is still its actual directed edge word, even though its endpoint
coordinates agree. No stationary occurrence is contracted or discarded.
-/
theorem unitCircuitChain_edges (degree : Nat.Positive.RootDegree) (two : 2 ≤ degree.value) :
    Polygon.Chain.edges (Vertex.unitCircuitVertex .first degree two 0).value
      (unitCircuitChain degree two).vertices =
        [Polygon.Chain.edges (Vertex.unitCircuitVertex .first degree two 0).value
            (unitQuarterChain .first degree two).vertices,
          Polygon.Chain.edges
            (Vertex.unitCircuitVertex .first degree two (Subdivision.unitCircuitStepCount degree two)).value
              (unitCircuitFirstSecondJoin degree two).vertices,
          Polygon.Chain.edges (Vertex.unitCircuitVertex .second degree two 0).value
            (unitQuarterChain .second degree two).vertices,
          Polygon.Chain.edges
            (Vertex.unitCircuitVertex .second degree two (Subdivision.unitCircuitStepCount degree two)).value
              (unitCircuitSecondThirdJoin degree two).vertices,
          Polygon.Chain.edges (Vertex.unitCircuitVertex .third degree two 0).value
            (unitQuarterChain .third degree two).vertices,
          Polygon.Chain.edges
            (Vertex.unitCircuitVertex .third degree two (Subdivision.unitCircuitStepCount degree two)).value
              (unitCircuitThirdFourthJoin degree two).vertices,
          Polygon.Chain.edges (Vertex.unitCircuitVertex .fourth degree two 0).value
            (unitQuarterChain .fourth degree two).vertices,
          Polygon.Chain.edges
            (Vertex.unitCircuitVertex .fourth degree two (Subdivision.unitCircuitStepCount degree two)).value
              (unitCircuitFourthFirstJoin degree two).vertices].flatten := by
  change Polygon.Chain.edges _
    ((((((((unitQuarterChain .first degree two).append (unitCircuitFirstSecondJoin degree two)).append
      (unitQuarterChain .second degree two)).append (unitCircuitSecondThirdJoin degree two)).append
      (unitQuarterChain .third degree two)).append (unitCircuitThirdFourthJoin degree two)).append
      (unitQuarterChain .fourth degree two)).append (unitCircuitFourthFirstJoin degree two)).vertices = _
  rewrite [Chain.Basic.UnitChain.edges_append, Chain.Basic.UnitChain.edges_append,
    Chain.Basic.UnitChain.edges_append, Chain.Basic.UnitChain.edges_append,
    Chain.Basic.UnitChain.edges_append, Chain.Basic.UnitChain.edges_append, Chain.Basic.UnitChain.edges_append]
  simp only [-eq_self, -iff_self, List.flatten_cons, List.flatten_nil, Append.append_nil, Append.append_assoc]
  rfl

end Purelib.RootIsolation.Power.Unit.Circuit.Chain

end

public section

namespace Purelib.RootIsolation.Power.Unit.Circuit.Chain

/-- Each original quarter boundary occurs in the same retained circuit source word.

The preceding stationary join supplies the displayed source occurrence.
All quarter chains and all four ordered joins remain in the original
word; the witness does not construct a new vertex or path preparation.
-/
theorem quarter_source (degree : Data.Nat.Positive.RootDegree) (degreeTwo : 2 ≤ degree.value)
    (quarter : Quarter.UnitCircuitQuarter) :
    ∃ vertex ∈ (unitCircuitChain degree degreeTwo).sourceVertices,
      vertex.value = Geometry.Gaussian.UnitCircle.Quarter.unitCircuitMultiplier quarter := by
  let first := (unitQuarterChain .first degree degreeTwo).append (unitCircuitFirstSecondJoin degree degreeTwo)
  let second := first.append (unitQuarterChain .second degree degreeTwo)
  let secondJoin := second.append (unitCircuitSecondThirdJoin degree degreeTwo)
  let third := secondJoin.append (unitQuarterChain .third degree degreeTwo)
  let thirdJoin := third.append (unitCircuitThirdFourthJoin degree degreeTwo)
  let fourth := thirdJoin.append (unitQuarterChain .fourth degree degreeTwo)
  have fromRight {vertex : Geometry.Gaussian.UnitCircle.Basic.UnitVertex}
      {start middle finish : Geometry.Gaussian.UnitCircle.Basic.UnitVertex}
      (left : Chain.Basic.UnitChain degree degreeTwo start middle)
      (right : Chain.Basic.UnitChain degree degreeTwo middle finish)
      (member : vertex ∈ right.sourceVertices) : vertex ∈ (left.append right).sourceVertices :=
    Eq.mpr (congrArg (List.Mem vertex) (Chain.Basic.UnitChain.sourceVertices_append left right))
      ((Data.List.Membership.mem_append).mpr (Or.inr member))
  have fromLeft {vertex : Geometry.Gaussian.UnitCircle.Basic.UnitVertex}
      {start middle finish : Geometry.Gaussian.UnitCircle.Basic.UnitVertex}
      (left : Chain.Basic.UnitChain degree degreeTwo start middle)
      (right : Chain.Basic.UnitChain degree degreeTwo middle finish)
      (member : vertex ∈ left.sourceVertices) : vertex ∈ (left.append right).sourceVertices :=
    Eq.mpr (congrArg (List.Mem vertex) (Chain.Basic.UnitChain.sourceVertices_append left right))
      ((Data.List.Membership.mem_append).mpr (Or.inl member))
  cases quarter with
  | first =>
    let vertex := Vertex.unitCircuitVertex .fourth degree degreeTwo
      (Subdivision.unitCircuitStepCount degree degreeTwo)
    have member : vertex ∈ (unitCircuitFourthFirstJoin degree degreeTwo).sourceVertices := List.Mem.head []
    exact ⟨vertex, fromRight fourth (unitCircuitFourthFirstJoin degree degreeTwo) member,
      (Join.unitCircuitQuarters_join degree degreeTwo).2.2.2.trans (Point.quarter_zero .first degree degreeTwo)⟩
  | second =>
    let vertex := Vertex.unitCircuitVertex .first degree degreeTwo
      (Subdivision.unitCircuitStepCount degree degreeTwo)
    have member : vertex ∈ (unitCircuitFirstSecondJoin degree degreeTwo).sourceVertices := List.Mem.head []
    have inFirst : vertex ∈ first.sourceVertices :=
      fromRight (unitQuarterChain .first degree degreeTwo) (unitCircuitFirstSecondJoin degree degreeTwo) member
    have inSecond := fromLeft first (unitQuarterChain .second degree degreeTwo) inFirst
    have inSecondJoin := fromLeft second (unitCircuitSecondThirdJoin degree degreeTwo) inSecond
    have inThird := fromLeft secondJoin (unitQuarterChain .third degree degreeTwo) inSecondJoin
    have inThirdJoin := fromLeft third (unitCircuitThirdFourthJoin degree degreeTwo) inThird
    have inFourth := fromLeft thirdJoin (unitQuarterChain .fourth degree degreeTwo) inThirdJoin
    exact ⟨vertex, fromLeft fourth (unitCircuitFourthFirstJoin degree degreeTwo) inFourth,
      (Join.unitCircuitQuarters_join degree degreeTwo).1.trans (Point.quarter_zero .second degree degreeTwo)⟩
  | third =>
    let vertex := Vertex.unitCircuitVertex .second degree degreeTwo
      (Subdivision.unitCircuitStepCount degree degreeTwo)
    have member : vertex ∈ (unitCircuitSecondThirdJoin degree degreeTwo).sourceVertices := List.Mem.head []
    have inSecondJoin := fromRight second (unitCircuitSecondThirdJoin degree degreeTwo) member
    have inThird := fromLeft secondJoin (unitQuarterChain .third degree degreeTwo) inSecondJoin
    have inThirdJoin := fromLeft third (unitCircuitThirdFourthJoin degree degreeTwo) inThird
    have inFourth := fromLeft thirdJoin (unitQuarterChain .fourth degree degreeTwo) inThirdJoin
    exact ⟨vertex, fromLeft fourth (unitCircuitFourthFirstJoin degree degreeTwo) inFourth,
      (Join.unitCircuitQuarters_join degree degreeTwo).2.1.trans (Point.quarter_zero .third degree degreeTwo)⟩
  | fourth =>
    let vertex := Vertex.unitCircuitVertex .third degree degreeTwo
      (Subdivision.unitCircuitStepCount degree degreeTwo)
    have member : vertex ∈ (unitCircuitThirdFourthJoin degree degreeTwo).sourceVertices := List.Mem.head []
    have inThirdJoin := fromRight third (unitCircuitThirdFourthJoin degree degreeTwo) member
    have inFourth := fromLeft thirdJoin (unitQuarterChain .fourth degree degreeTwo) inThirdJoin
    exact ⟨vertex, fromLeft fourth (unitCircuitFourthFirstJoin degree degreeTwo) inFourth,
      (Join.unitCircuitQuarters_join degree degreeTwo).2.2.1.trans (Point.quarter_zero .fourth degree degreeTwo)⟩

end Purelib.RootIsolation.Power.Unit.Circuit.Chain

end

public section

namespace Purelib.RootIsolation.Power.Unit.Circuit.Chain

open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter unitCircuitMultiplier)

/-- The same quarter source values occur at every original bounded source index, excluding only the final endpoint. -/
theorem unitQuarterChain_source_values (quarter : UnitCircuitQuarter)
    (degree : Data.Nat.Positive.RootDegree) (two : 2 ≤ degree.value) :
    (unitQuarterChain quarter degree two).sourceVertices.map (fun vertex : UnitVertex => vertex.value) =
      List.ofFn (fun index : Fin (Subdivision.unitCircuitStepCount degree two) =>
        (Vertex.unitCircuitVertex quarter degree two index.val).value) :=
  (Chain.Basic.UnitChain.sourceVertices_edges (unitQuarterChain quarter degree two)).trans
    ((congrArg (List.map Prod.fst) (unitQuarterChain_edges quarter degree two)).trans
      (OfFn.Basic.map_ofFn (function := fun index : Fin (Subdivision.unitCircuitStepCount degree two) =>
        ((Vertex.unitCircuitVertex quarter degree two index.val).value,
          (Vertex.unitCircuitVertex quarter degree two (index.val + 1)).value)) (transform := Prod.fst)))

/-- The original complete source word retains all four quarter blocks and their four stationary join sources.

Each unit vertex remains at its original source occurrence. The displayed
list reads only their scalar values; no chain, source preparation, or
root cache is reconstructed or identified from a length equality.
-/
theorem unitCircuitChain_source_values (degree : Data.Nat.Positive.RootDegree) (two : 2 ≤ degree.value) :
    (unitCircuitChain degree two).sourceVertices.map (fun vertex : UnitVertex => vertex.value) =
      (List.ofFn (fun index : Fin (Subdivision.unitCircuitStepCount degree two) =>
          (Vertex.unitCircuitVertex .first degree two index.val).value) ++ [unitCircuitMultiplier .second]) ++
      ((List.ofFn (fun index : Fin (Subdivision.unitCircuitStepCount degree two) =>
          (Vertex.unitCircuitVertex .second degree two index.val).value) ++ [unitCircuitMultiplier .third]) ++
      ((List.ofFn (fun index : Fin (Subdivision.unitCircuitStepCount degree two) =>
          (Vertex.unitCircuitVertex .third degree two index.val).value) ++ [unitCircuitMultiplier .fourth]) ++
      (List.ofFn (fun index : Fin (Subdivision.unitCircuitStepCount degree two) =>
          (Vertex.unitCircuitVertex .fourth degree two index.val).value) ++ [unitCircuitMultiplier .first]))) := by
  have sources : (unitCircuitChain degree two).sourceVertices =
      (((((((unitQuarterChain .first degree two).sourceVertices ++
          [(Vertex.unitCircuitVertex .first degree two (Subdivision.unitCircuitStepCount degree two))]).append
          (unitQuarterChain .second degree two).sourceVertices).append
          [(Vertex.unitCircuitVertex .second degree two (Subdivision.unitCircuitStepCount degree two))]).append
          (unitQuarterChain .third degree two).sourceVertices).append
          [(Vertex.unitCircuitVertex .third degree two (Subdivision.unitCircuitStepCount degree two))]).append
          (unitQuarterChain .fourth degree two).sourceVertices).append
          [(Vertex.unitCircuitVertex .fourth degree two (Subdivision.unitCircuitStepCount degree two))] := by
    unfold unitCircuitChain
    rewrite [Chain.Basic.UnitChain.sourceVertices_append, Chain.Basic.UnitChain.sourceVertices_append,
      Chain.Basic.UnitChain.sourceVertices_append, Chain.Basic.UnitChain.sourceVertices_append,
      Chain.Basic.UnitChain.sourceVertices_append, Chain.Basic.UnitChain.sourceVertices_append,
      Chain.Basic.UnitChain.sourceVertices_append]
    rfl
  have firstRead : (Vertex.unitCircuitVertex .first degree two
      (Subdivision.unitCircuitStepCount degree two)).value = unitCircuitMultiplier .second :=
    (Join.unitCircuitQuarters_join degree two).1.trans (Point.quarter_zero .second degree two)
  have secondRead : (Vertex.unitCircuitVertex .second degree two
      (Subdivision.unitCircuitStepCount degree two)).value = unitCircuitMultiplier .third :=
    (Join.unitCircuitQuarters_join degree two).2.1.trans (Point.quarter_zero .third degree two)
  have thirdRead : (Vertex.unitCircuitVertex .third degree two
      (Subdivision.unitCircuitStepCount degree two)).value = unitCircuitMultiplier .fourth :=
    (Join.unitCircuitQuarters_join degree two).2.2.1.trans (Point.quarter_zero .fourth degree two)
  have fourthRead : (Vertex.unitCircuitVertex .fourth degree two
      (Subdivision.unitCircuitStepCount degree two)).value = unitCircuitMultiplier .first :=
    (Join.unitCircuitQuarters_join degree two).2.2.2.trans (Point.quarter_zero .first degree two)
  have appendValues {first last : List UnitVertex} {firstValues lastValues : List Canonical}
      (left : first.map (fun vertex => vertex.value) = firstValues)
      (right : last.map (fun vertex => vertex.value) = lastValues) :
      (first ++ last).map (fun vertex => vertex.value) = firstValues ++ lastValues :=
    (Map.map_append (fun vertex : UnitVertex => vertex.value) first last).trans
      (congrArg₂ List.append left right)
  have firstJoin : [(Vertex.unitCircuitVertex .first degree two
      (Subdivision.unitCircuitStepCount degree two))].map (fun vertex => vertex.value) =
        [unitCircuitMultiplier .second] := congrArg (fun value : Canonical => [value]) firstRead
  have secondJoin : [(Vertex.unitCircuitVertex .second degree two
      (Subdivision.unitCircuitStepCount degree two))].map (fun vertex => vertex.value) =
        [unitCircuitMultiplier .third] := congrArg (fun value : Canonical => [value]) secondRead
  have thirdJoin : [(Vertex.unitCircuitVertex .third degree two
      (Subdivision.unitCircuitStepCount degree two))].map (fun vertex => vertex.value) =
        [unitCircuitMultiplier .fourth] := congrArg (fun value : Canonical => [value]) thirdRead
  have fourthJoin : [(Vertex.unitCircuitVertex .fourth degree two
      (Subdivision.unitCircuitStepCount degree two))].map (fun vertex => vertex.value) =
        [unitCircuitMultiplier .first] := congrArg (fun value : Canonical => [value]) fourthRead
  have mapped := appendValues (appendValues (appendValues (appendValues (appendValues (appendValues
    (appendValues (unitQuarterChain_source_values .first degree two) firstJoin)
      (unitQuarterChain_source_values .second degree two)) secondJoin)
      (unitQuarterChain_source_values .third degree two)) thirdJoin)
      (unitQuarterChain_source_values .fourth degree two)) fourthJoin
  have values := (congrArg (fun entries : List UnitVertex =>
    entries.map (fun vertex : UnitVertex => vertex.value)) sources).trans mapped
  simpa only [-eq_self, -iff_self, Append.append_assoc] using values

/-- Both retained concatenation parts reject the same displayed target. -/
private theorem append_avoids {target : Canonical} {first last : List Canonical}
    (firstAvoids : ∀ value ∈ first, value ≠ target) (lastAvoids : ∀ value ∈ last, value ≠ target) :
    ∀ value ∈ first ++ last, value ≠ target := by
  intro value member
  rcases Membership.mem_append.mp member with before | after
  · exact firstAvoids value before
  · exact lastAvoids value after

/-- A retained singleton rejects a different displayed target. -/
private theorem singleton_avoids {value target : Canonical} (different : value ≠ target) :
    ∀ found ∈ [value], found ≠ target := by
  intro found member same
  exact different ((Membership.mem_singleton.mp member).symm.trans same)

/-- An original quarter source cannot have another quarter's exact axis value. -/
private theorem quarter_avoids (quarter target : UnitCircuitQuarter)
    (degree : Data.Nat.Positive.RootDegree) (two : 2 ≤ degree.value) (different : quarter ≠ target) :
    ∀ value ∈ List.ofFn (fun index : Fin (Subdivision.unitCircuitStepCount degree two) =>
      (Vertex.unitCircuitVertex quarter degree two index.val).value), value ≠ unitCircuitMultiplier target := by
  intro value member same
  obtain ⟨index, reading⟩ := OfFn.Basic.mem_ofFn.mp member
  exact different (Point.source_multiplier_eq quarter target degree two index.val index.isLt
    (reading.trans same)).symm

/-- A found target lies inside its actual retained middle block when both exterior blocks reject it. -/
private theorem index_in_middle (before middle after : List Canonical) (target : Canonical)
    (beforeAvoids : ∀ value ∈ before, value ≠ target) (afterAvoids : ∀ value ∈ after, value ≠ target)
    (index : Fin ((before ++ middle) ++ after).length)
    (reading : (((before ++ middle) ++ after)[index.val]'index.isLt) = target) :
    before.length ≤ index.val ∧ index.val < before.length + middle.length := by
  have lengths : ((before ++ middle) ++ after).length = before.length + middle.length + after.length :=
    (Append.length_append (before ++ middle) after).trans
      (congrArg (fun value : Nat => value + after.length) (Append.length_append before middle))
  by_cases beforeBound : index.val < before.length
  · have regroup := _root_.getElem_congr
      (valid := fun entries : List Canonical => fun position : Nat => position < entries.length)
      (c := (before ++ middle) ++ after) (d := before ++ (middle ++ after))
      (i := index.val) (j := index.val) (Append.append_assoc before middle after) rfl index.isLt
    have selected := regroup.trans (Append.getElem_append_left before (middle ++ after) index.val
      beforeBound (index.isLt.trans_eq (congrArg List.length (Append.append_assoc before middle after))))
    exact (beforeAvoids _ (List.getElem_mem beforeBound) (selected.symm.trans reading)).elim
  · have lower : before.length ≤ index.val := Nat.le_of_not_gt beforeBound
    by_cases middleBound : index.val < before.length + middle.length
    · exact ⟨lower, middleBound⟩
    · have prefixRead := Append.length_append before middle
      have inAfter : index.val - (before ++ middle).length < after.length := by
        have totalBound := index.isLt
        omega0
      have shifted : index.val = (before ++ middle).length + (index.val - (before ++ middle).length) := by
        omega0
      have shiftRead := _root_.getElem_congr
        (valid := fun entries : List Canonical => fun position : Nat => position < entries.length)
        (c := (before ++ middle) ++ after) (d := (before ++ middle) ++ after)
        (i := index.val) (j := (before ++ middle).length + (index.val - (before ++ middle).length))
        rfl shifted index.isLt
      have selected := shiftRead.trans (Append.getElem_append_right (before ++ middle) after
        (index.val - (before ++ middle).length) inAfter
          (Eq.mp (congrArg (fun value : Nat => value < ((before ++ middle) ++ after).length) shifted) index.isLt))
      exact (afterAvoids _ (List.getElem_mem inAfter) (selected.symm.trans reading)).elim

/-- Reading a mapped source word uses the same supplied list and bounded source index. -/
private theorem mapped_source_value (sources : List UnitVertex) (position : Fin sources.length)
    (bounded : position.val < (sources.map (fun vertex => vertex.value)).length) :
    (sources.map (fun vertex => vertex.value))[position.val]'bounded = (sources.get position).value :=
  Map.getElem_map (fun vertex : UnitVertex => vertex.value) sources position.val position.isLt bounded

/-- Prefixing a retained list by one source adds one to its supplied scalar length. -/
private theorem singleton_append_length (head : Canonical) (tail : List Canonical) (size : Nat)
    (lengthRead : tail.length = size) : ([head] ++ tail).length = size + 1 :=
  (show ([head] ++ tail).length = tail.length + 1 from rfl).trans
    (congrArg (fun value : Nat => value + 1) lengthRead)

/-- Every occurrence of a noninitial exact quarter value lies in its original join-and-quarter source block. -/
private theorem quarter_source_bounds (quarter : UnitCircuitQuarter)
    (degree : Data.Nat.Positive.RootDegree) (two : 2 ≤ degree.value)
    (position : Fin (unitCircuitChain degree two).sourceVertices.length)
    (reading : ((unitCircuitChain degree two).sourceVertices.get position).value = unitCircuitMultiplier quarter) :
    match quarter with
    | .first => True
    | .second => Subdivision.unitCircuitStepCount degree two ≤ position.val ∧
        position.val < 2 * Subdivision.unitCircuitStepCount degree two + 1
    | .third => 2 * Subdivision.unitCircuitStepCount degree two + 1 ≤ position.val ∧
        position.val < 3 * Subdivision.unitCircuitStepCount degree two + 2
    | .fourth => 3 * Subdivision.unitCircuitStepCount degree two + 2 ≤ position.val ∧
        position.val < 4 * Subdivision.unitCircuitStepCount degree two + 3 := by
  let n := Subdivision.unitCircuitStepCount degree two
  let q1 := List.ofFn (fun index : Fin n => (Vertex.unitCircuitVertex .first degree two index.val).value)
  let q2 := List.ofFn (fun index : Fin n => (Vertex.unitCircuitVertex .second degree two index.val).value)
  let q3 := List.ofFn (fun index : Fin n => (Vertex.unitCircuitVertex .third degree two index.val).value)
  let q4 := List.ofFn (fun index : Fin n => (Vertex.unitCircuitVertex .fourth degree two index.val).value)
  let values := (unitCircuitChain degree two).sourceVertices.map (fun vertex : UnitVertex => vertex.value)
  have wordRead : values = (q1 ++ [unitCircuitMultiplier .second]) ++
      ((q2 ++ [unitCircuitMultiplier .third]) ++
      ((q3 ++ [unitCircuitMultiplier .fourth]) ++ (q4 ++ [unitCircuitMultiplier .first]))) :=
    unitCircuitChain_source_values degree two
  have q1Length : q1.length = n := OfFn.Basic.length_ofFn
  have q2Length : q2.length = n := OfFn.Basic.length_ofFn
  have q3Length : q3.length = n := OfFn.Basic.length_ofFn
  have q4Length : q4.length = n := OfFn.Basic.length_ofFn
  have mappedBound : position.val < values.length :=
    position.isLt.trans_eq (Map.length_map (fun vertex : UnitVertex => vertex.value)
      (unitCircuitChain degree two).sourceVertices).symm
  have scalarRead :=
    (mapped_source_value (unitCircuitChain degree two).sourceVertices position mappedBound).trans reading
  have atCut (before middle after : List Canonical) (cutRead : values = (before ++ middle) ++ after)
      (beforeAvoids : ∀ value ∈ before, value ≠ unitCircuitMultiplier quarter)
      (afterAvoids : ∀ value ∈ after, value ≠ unitCircuitMultiplier quarter) :
      before.length ≤ position.val ∧ position.val < before.length + middle.length := by
    let original : Fin ((before ++ middle) ++ after).length :=
      ⟨position.val, mappedBound.trans_eq (congrArg List.length cutRead)⟩
    have selected : (((before ++ middle) ++ after)[original.val]'original.isLt) = unitCircuitMultiplier quarter :=
      (_root_.getElem_congr
        (valid := fun entries : List Canonical => fun position : Nat => position < entries.length)
        (c := values) (d := (before ++ middle) ++ after) (i := position.val) (j := position.val)
        cutRead rfl mappedBound).symm.trans scalarRead
    exact index_in_middle before middle after (unitCircuitMultiplier quarter) beforeAvoids afterAvoids original selected
  cases quarter with
  | first => exact True.intro
  | second =>
    let before := q1
    let middle := [unitCircuitMultiplier .second] ++ q2
    let after := [unitCircuitMultiplier .third] ++
      (q3 ++ ([unitCircuitMultiplier .fourth] ++ (q4 ++ [unitCircuitMultiplier .first])))
    have grouped : values = (before ++ middle) ++ after := wordRead.trans (by
      dsimp only [before, middle, after]
      simp only [-eq_self, -iff_self, Append.append_assoc]
      rfl)
    have beforeAvoids : ∀ value ∈ before, value ≠ unitCircuitMultiplier .second :=
      quarter_avoids .first .second degree two (by decide)
    have afterAvoids : ∀ value ∈ after, value ≠ unitCircuitMultiplier .second :=
      append_avoids (singleton_avoids (by decide))
      (append_avoids (quarter_avoids .third .second degree two (by decide))
        (append_avoids (singleton_avoids (by decide))
          (append_avoids (quarter_avoids .fourth .second degree two (by decide))
            (singleton_avoids (by decide)))))
    have beforeLength : before.length = n := q1Length
    have middleLength : middle.length = n + 1 :=
      singleton_append_length (unitCircuitMultiplier .second) q2 n q2Length
    rcases atCut before middle after grouped beforeAvoids afterAvoids with ⟨lower, upper⟩
    have lowerRead := beforeLength.symm.trans_le lower
    have upperRead := upper.trans_eq (congrArg₂ Nat.add beforeLength middleLength)
    constructor <;> omega0
  | third =>
    let before := q1 ++ ([unitCircuitMultiplier .second] ++ q2)
    let middle := [unitCircuitMultiplier .third] ++ q3
    let after := [unitCircuitMultiplier .fourth] ++ (q4 ++ [unitCircuitMultiplier .first])
    have grouped : values = (before ++ middle) ++ after := wordRead.trans (by
      dsimp only [before, middle, after]
      simp only [-eq_self, -iff_self, Append.append_assoc]
      rfl)
    have beforeAvoids : ∀ value ∈ before, value ≠ unitCircuitMultiplier .third :=
      append_avoids (quarter_avoids .first .third degree two (by decide))
      (append_avoids (singleton_avoids (by decide)) (quarter_avoids .second .third degree two (by decide)))
    have afterAvoids : ∀ value ∈ after, value ≠ unitCircuitMultiplier .third :=
      append_avoids (singleton_avoids (by decide))
      (append_avoids (quarter_avoids .fourth .third degree two (by decide)) (singleton_avoids (by decide)))
    have beforeLength : before.length = 2 * n + 1 :=
      (Append.length_append q1 ([unitCircuitMultiplier .second] ++ q2)).trans
        ((congrArg₂ Nat.add q1Length
          (singleton_append_length (unitCircuitMultiplier .second) q2 n q2Length)).trans
          (by omega0 : n + (n + 1) = 2 * n + 1))
    have middleLength : middle.length = n + 1 :=
      singleton_append_length (unitCircuitMultiplier .third) q3 n q3Length
    rcases atCut before middle after grouped beforeAvoids afterAvoids with ⟨lower, upper⟩
    have lowerRead := beforeLength.symm.trans_le lower
    have upperRead := upper.trans_eq (congrArg₂ Nat.add beforeLength middleLength)
    constructor <;> omega0
  | fourth =>
    let before := q1 ++ ([unitCircuitMultiplier .second] ++ (q2 ++ ([unitCircuitMultiplier .third] ++ q3)))
    let middle := [unitCircuitMultiplier .fourth] ++ q4
    let after := [unitCircuitMultiplier .first]
    have grouped : values = (before ++ middle) ++ after := wordRead.trans (by
      dsimp only [before, middle, after]
      simp only [-eq_self, -iff_self, Append.append_assoc]
      rfl)
    have beforeAvoids : ∀ value ∈ before, value ≠ unitCircuitMultiplier .fourth :=
      append_avoids (quarter_avoids .first .fourth degree two (by decide))
      (append_avoids (singleton_avoids (by decide))
        (append_avoids (quarter_avoids .second .fourth degree two (by decide))
          (append_avoids (singleton_avoids (by decide)) (quarter_avoids .third .fourth degree two (by decide)))))
    have afterAvoids : ∀ value ∈ after, value ≠ unitCircuitMultiplier .fourth :=
      singleton_avoids (by decide)
    have tailLength : (q2 ++ ([unitCircuitMultiplier .third] ++ q3)).length = 2 * n + 1 :=
      (Append.length_append q2 ([unitCircuitMultiplier .third] ++ q3)).trans
        ((congrArg₂ Nat.add q2Length
          (singleton_append_length (unitCircuitMultiplier .third) q3 n q3Length)).trans
          (by omega0 : n + (n + 1) = 2 * n + 1))
    have beforeLength : before.length = 3 * n + 2 :=
      (Append.length_append q1 ([unitCircuitMultiplier .second] ++
        (q2 ++ ([unitCircuitMultiplier .third] ++ q3)))).trans
          ((congrArg₂ Nat.add q1Length (singleton_append_length (unitCircuitMultiplier .second)
            (q2 ++ ([unitCircuitMultiplier .third] ++ q3)) (2 * n + 1) tailLength)).trans
            (by omega0 : n + (2 * n + 1 + 1) = 3 * n + 2))
    have middleLength : middle.length = n + 1 :=
      singleton_append_length (unitCircuitMultiplier .fourth) q4 n q4Length
    rcases atCut before middle after grouped beforeAvoids afterAvoids with ⟨lower, upper⟩
    have lowerRead := beforeLength.symm.trans_le lower
    have upperRead := upper.trans_eq (congrArg₂ Nat.add beforeLength middleLength)
    constructor <;> omega0

/-- Actual source occurrences of plus-i, minus-one and minus-i occur strictly after the start in that order.

The original source word and quarter geometry exclude each axis value
from every other quarter block. The four stationary join occurrences
remain in their exact positions; no phase, winding or count-only source
identification is used.
-/
theorem source_quarters_order (degree : Data.Nat.Positive.RootDegree) (two : 2 ≤ degree.value)
    (upper middle lower : Fin (unitCircuitChain degree two).sourceVertices.length)
    (upperRead : ((unitCircuitChain degree two).sourceVertices.get upper).value = unitCircuitMultiplier .second)
    (middleRead : ((unitCircuitChain degree two).sourceVertices.get middle).value = unitCircuitMultiplier .third)
    (lowerRead : ((unitCircuitChain degree two).sourceVertices.get lower).value = unitCircuitMultiplier .fourth) :
    0 < upper.val ∧ upper.val < middle.val ∧ middle.val < lower.val := by
  have upperBounds := quarter_source_bounds .second degree two upper upperRead
  have middleBounds := quarter_source_bounds .third degree two middle middleRead
  have lowerBounds := quarter_source_bounds .fourth degree two lower lowerRead
  rcases upperBounds with ⟨upperLower, upperUpper⟩
  rcases middleBounds with ⟨middleLower, middleUpper⟩
  rcases lowerBounds with ⟨lowerLower, lowerUpper⟩
  have positive := Subdivision.unitCircuitStepCount_pos degree two
  constructor
  · omega0
  · constructor <;> omega0

end Purelib.RootIsolation.Power.Unit.Circuit.Chain

end

public section

namespace Purelib.RootIsolation.Power.Unit.Circuit.Chain

open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter unitCircuitMultiplier)

/-- A neutral retained join-and-quarter block reads its same bounded interior occurrence.

Only the supplied list values and natural offset enter the two original
concatenation readbacks. The quarter point program is absent from this
proof boundary, while every original source occurrence is retained.
-/
private theorem getElem_in_corner_block (before points after : List Canonical) (corner : Canonical)
    (position : Fin ((before ++ ([corner] ++ points)) ++ after).length)
    (offset : Nat) (pointBound : offset < points.length)
    (shifted : position.val = (before ++ [corner]).length + offset) :
    (((before ++ ([corner] ++ points)) ++ after)[position.val]'position.isLt) = points[offset]'pointBound := by
  let headWord := before ++ [corner]
  have grouped : ((before ++ ([corner] ++ points)) ++ after) = headWord ++ (points ++ after) := by
    dsimp only [headWord]
    simp only [-eq_self, -iff_self, Append.append_assoc]
    rfl
  have combinedBound : headWord.length + offset < (headWord ++ (points ++ after)).length :=
    Eq.mp (congrArg₂ (fun index size : Nat => index < size) shifted (congrArg List.length grouped)) position.isLt
  have afterBound : offset < (points ++ after).length :=
    pointBound.trans_le ((Nat.le_add_right points.length after.length).trans_eq
      (Append.length_append points after).symm)
  have selected := _root_.getElem_congr
    (valid := fun entries : List Canonical => fun index : Nat => index < entries.length)
    (c := (before ++ ([corner] ++ points)) ++ after) (d := headWord ++ (points ++ after))
    (i := position.val) (j := headWord.length + offset) grouped shifted position.isLt
  exact selected.trans ((Append.getElem_append_right headWord (points ++ after) offset afterBound combinedBound).trans
    (Append.getElem_append_left points after offset pointBound afterBound))

/-- A supplied join-and-list block reads its corner only at the join or its first original entry.

The finite value function and its scalar zero-index law are supplied
values. The original concatenation and ofFn readbacks retain the same
bounded occurrence, independently of any quarter point program.
-/
private theorem index_at_corner (count : Nat) (values : Fin count → Canonical) (corner : Canonical)
    (ownZero : ∀ index : Fin count, values index = corner → index.val = 0)
    (before after : List Canonical)
    (position : Fin ((before ++ ([corner] ++ List.ofFn values)) ++ after).length)
    (lower : before.length ≤ position.val)
    (upper : position.val < before.length + count + 1)
    (reading : (((before ++ ([corner] ++ List.ofFn values)) ++ after)[position.val]'position.isLt) = corner) :
    position.val = before.length ∨ position.val = before.length + 1 := by
  by_cases atJoin : position.val = before.length
  · exact .inl atJoin
  · let points := List.ofFn values
    let headWord := before ++ [corner]
    let offset := position.val - (before.length + 1)
    have localBound : offset < count := by
      change position.val - (before.length + 1) < count
      omega0
    have prefixLength : headWord.length = before.length + 1 := Append.length_append before _
    have shifted : position.val = headWord.length + offset := by
      change position.val = headWord.length + (position.val - (before.length + 1))
      omega0
    have pointBound : offset < points.length := localBound.trans_eq OfFn.Basic.length_ofFn.symm
    have blockRead := getElem_in_corner_block before points after corner position offset pointBound shifted
    have inList : points[offset]'pointBound = corner := blockRead.symm.trans reading
    let original : Fin count := ⟨offset, localBound⟩
    have originalRead : values original = corner :=
      (OfFn.Basic.getElem_ofFn values original pointBound).symm.trans inList
    have zero : offset = 0 := ownZero original originalRead
    apply Or.inr
    calc
      position.val = headWord.length + offset := shifted
      _ = headWord.length := (congrArg (fun value : Nat => headWord.length + value) zero).trans
        (Nat.add_zero _)
      _ = before.length + 1 := prefixLength

/-- Reading a corner in its original join-and-quarter block selects the join or the quarter's zero entry.

The bounded index retains the exact original concatenation occurrence.
The quarter's own scalar index law excludes every positive local clock,
so no stationary duplicate is merged with its neighbor.
-/
private theorem index_at_quarter_corner (quarter : UnitCircuitQuarter)
    (degree : Data.Nat.Positive.RootDegree) (two : 2 ≤ degree.value)
    (before after : List Canonical)
    (position : Fin ((before ++ ([unitCircuitMultiplier quarter] ++
      List.ofFn (fun index : Fin (Subdivision.unitCircuitStepCount degree two) =>
        (Vertex.unitCircuitVertex quarter degree two index.val).value))) ++ after).length)
    (lower : before.length ≤ position.val)
    (upper : position.val < before.length + Subdivision.unitCircuitStepCount degree two + 1)
    (reading : (((before ++ ([unitCircuitMultiplier quarter] ++
      List.ofFn (fun index : Fin (Subdivision.unitCircuitStepCount degree two) =>
        (Vertex.unitCircuitVertex quarter degree two index.val).value))) ++ after)[position.val]'position.isLt) =
      unitCircuitMultiplier quarter) :
    position.val = before.length ∨ position.val = before.length + 1 :=
  index_at_corner (Subdivision.unitCircuitStepCount degree two)
    (fun index : Fin (Subdivision.unitCircuitStepCount degree two) =>
      (Vertex.unitCircuitVertex quarter degree two index.val).value)
    (unitCircuitMultiplier quarter)
    (fun index own => by
      change Point.unitCircuitPoint quarter degree two index.val = unitCircuitMultiplier quarter at own
      exact Point.multiplier_index_zero quarter degree two index.val own)
    before after position lower upper reading

/-- Every noninitial quarter value occupies exactly its original stationary join or next zero source.

The original source word determines both bounded occurrences. The scalar
quarter-point equation excludes positive local clocks while retaining the
two complete source occurrences as distinct positions.
-/
theorem source_quarter_locations (quarter : UnitCircuitQuarter)
    (degree : Data.Nat.Positive.RootDegree) (two : 2 ≤ degree.value)
    (position : Fin (unitCircuitChain degree two).sourceVertices.length)
    (reading : ((unitCircuitChain degree two).sourceVertices.get position).value = unitCircuitMultiplier quarter) :
    let n := Subdivision.unitCircuitStepCount degree two
    match quarter with
    | .first => True
    | .second => position.val = n ∨ position.val = n + 1
    | .third => position.val = 2 * n + 1 ∨ position.val = 2 * n + 2
    | .fourth => position.val = 3 * n + 2 ∨ position.val = 3 * n + 3 := by
  let n := Subdivision.unitCircuitStepCount degree two
  let q1 := List.ofFn (fun index : Fin n => (Vertex.unitCircuitVertex .first degree two index.val).value)
  let q2 := List.ofFn (fun index : Fin n => (Vertex.unitCircuitVertex .second degree two index.val).value)
  let q3 := List.ofFn (fun index : Fin n => (Vertex.unitCircuitVertex .third degree two index.val).value)
  let q4 := List.ofFn (fun index : Fin n => (Vertex.unitCircuitVertex .fourth degree two index.val).value)
  let values := (unitCircuitChain degree two).sourceVertices.map (fun vertex : UnitVertex => vertex.value)
  have wordRead : values = (q1 ++ [unitCircuitMultiplier .second]) ++
      ((q2 ++ [unitCircuitMultiplier .third]) ++
      ((q3 ++ [unitCircuitMultiplier .fourth]) ++ (q4 ++ [unitCircuitMultiplier .first]))) :=
    unitCircuitChain_source_values degree two
  have bounds := quarter_source_bounds quarter degree two position reading
  have mappedBound : position.val < values.length :=
    position.isLt.trans_eq (Map.length_map (fun vertex : UnitVertex => vertex.value)
      (unitCircuitChain degree two).sourceVertices).symm
  have scalarRead := (mapped_source_value (unitCircuitChain degree two).sourceVertices position mappedBound).trans
    reading
  have atCut (before after : List Canonical)
      (grouped : values = (before ++ ([unitCircuitMultiplier quarter] ++
        List.ofFn (fun index : Fin n => (Vertex.unitCircuitVertex quarter degree two index.val).value))) ++ after)
      (lower : before.length ≤ position.val) (upper : position.val < before.length + n + 1) :
      position.val = before.length ∨ position.val = before.length + 1 := by
    let original : Fin ((before ++ ([unitCircuitMultiplier quarter] ++
      List.ofFn (fun index : Fin n =>
        (Vertex.unitCircuitVertex quarter degree two index.val).value))) ++ after).length :=
      ⟨position.val, mappedBound.trans_eq (congrArg List.length grouped)⟩
    have selected := (_root_.getElem_congr
      (valid := fun entries : List Canonical => fun index : Nat => index < entries.length)
      (c := values) (d := (before ++ ([unitCircuitMultiplier quarter] ++
        List.ofFn (fun index : Fin n => (Vertex.unitCircuitVertex quarter degree two index.val).value))) ++ after)
      (i := position.val) (j := position.val) grouped rfl mappedBound).symm.trans scalarRead
    exact index_at_quarter_corner quarter degree two before after original lower upper selected
  cases quarter with
  | first => exact True.intro
  | second =>
    let before := q1
    let after := [unitCircuitMultiplier .third] ++
      (q3 ++ ([unitCircuitMultiplier .fourth] ++ (q4 ++ [unitCircuitMultiplier .first])))
    have grouped : values = (before ++ ([unitCircuitMultiplier .second] ++ q2)) ++ after := wordRead.trans (by
      dsimp only [before, after]
      simp only [-eq_self, -iff_self, Append.append_assoc]
      rfl)
    have lengthRead : before.length = n := OfFn.Basic.length_ofFn
    have lower : before.length ≤ position.val := lengthRead.trans_le bounds.1
    have upper : position.val < before.length + n + 1 := by
      have old := bounds.2
      omega0
    exact Eq.mp (congrArg (fun size : Nat => position.val = size ∨ position.val = size + 1) lengthRead)
      (atCut before after grouped lower upper)
  | third =>
    let before := q1 ++ ([unitCircuitMultiplier .second] ++ q2)
    let after := [unitCircuitMultiplier .fourth] ++ (q4 ++ [unitCircuitMultiplier .first])
    have grouped : values = (before ++ ([unitCircuitMultiplier .third] ++ q3)) ++ after := wordRead.trans (by
      dsimp only [before, after]
      simp only [-eq_self, -iff_self, Append.append_assoc]
      rfl)
    have lengthRead : before.length = 2 * n + 1 :=
      (Append.length_append q1 ([unitCircuitMultiplier .second] ++ q2)).trans
        ((congrArg₂ Nat.add (OfFn.Basic.length_ofFn (function := fun index : Fin n =>
          (Vertex.unitCircuitVertex .first degree two index.val).value))
          (singleton_append_length (unitCircuitMultiplier .second) q2 n OfFn.Basic.length_ofFn)).trans
            (by omega0 : n + (n + 1) = 2 * n + 1))
    have lower : before.length ≤ position.val := lengthRead.trans_le bounds.1
    have upper : position.val < before.length + n + 1 := by
      have old := bounds.2
      omega0
    rcases atCut before after grouped lower upper with left | right
    · exact .inl (left.trans lengthRead)
    · exact .inr (right.trans ((congrArg (fun size : Nat => size + 1) lengthRead).trans (by omega0)))
  | fourth =>
    let before := q1 ++ ([unitCircuitMultiplier .second] ++ (q2 ++ ([unitCircuitMultiplier .third] ++ q3)))
    let after := [unitCircuitMultiplier .first]
    have grouped : values = (before ++ ([unitCircuitMultiplier .fourth] ++ q4)) ++ after := wordRead.trans (by
      dsimp only [before, after]
      simp only [-eq_self, -iff_self, Append.append_assoc]
      rfl)
    have tailLength : (q2 ++ ([unitCircuitMultiplier .third] ++ q3)).length = 2 * n + 1 :=
      (Append.length_append q2 ([unitCircuitMultiplier .third] ++ q3)).trans
        ((congrArg₂ Nat.add (OfFn.Basic.length_ofFn (function := fun index : Fin n =>
          (Vertex.unitCircuitVertex .second degree two index.val).value))
          (singleton_append_length (unitCircuitMultiplier .third) q3 n OfFn.Basic.length_ofFn)).trans
            (by omega0 : n + (n + 1) = 2 * n + 1))
    have lengthRead : before.length = 3 * n + 2 :=
      (Append.length_append q1 ([unitCircuitMultiplier .second] ++
        (q2 ++ ([unitCircuitMultiplier .third] ++ q3)))).trans
          ((congrArg₂ Nat.add (OfFn.Basic.length_ofFn (function := fun index : Fin n =>
            (Vertex.unitCircuitVertex .first degree two index.val).value))
            (singleton_append_length (unitCircuitMultiplier .second)
              (q2 ++ ([unitCircuitMultiplier .third] ++ q3)) (2 * n + 1) tailLength)).trans
                (by omega0 : n + (2 * n + 1 + 1) = 3 * n + 2))
    have lower : before.length ≤ position.val := lengthRead.trans_le bounds.1
    have upper : position.val < before.length + n + 1 := by
      have old := bounds.2
      omega0
    rcases atCut before after grouped lower upper with left | right
    · exact .inl (left.trans lengthRead)
    · exact .inr (right.trans ((congrArg (fun size : Nat => size + 1) lengthRead).trans (by omega0)))

end Purelib.RootIsolation.Power.Unit.Circuit.Chain

end

public section

namespace Purelib.RootIsolation.Power.Unit.Circuit.Chain

open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.Geometry.Gaussian.UnitCircle.Quarter (UnitCircuitQuarter unitCircuitMultiplier)

/-- The original circuit source word has its four quarter lists and four retained join occurrences. -/
theorem source_length (degree : Data.Nat.Positive.RootDegree) (two : 2 ≤ degree.value) :
    (unitCircuitChain degree two).sourceVertices.length =
      4 * Subdivision.unitCircuitStepCount degree two + 4 := by
  have original := (Map.length_map (fun vertex : UnitVertex => vertex.value)
    (unitCircuitChain degree two).sourceVertices).symm.trans
      (congrArg List.length (unitCircuitChain_source_values degree two))
  simp only [-eq_self, -iff_self, Append.length_append, List.length_cons, List.length_nil,
    OfFn.Basic.length_ofFn] at original
  omega0

/-- The original start offset of each quarter's source list inside the complete circuit source word. -/
private def sourceOffset (quarter : UnitCircuitQuarter) (count : Nat) : Nat :=
  match quarter with
  | .first => 0
  | .second => count + 1
  | .third => 2 * count + 2
  | .fourth => 3 * count + 3

/-- The endpoint multiplier after each original quarter list. -/
private def followingQuarter : UnitCircuitQuarter → UnitCircuitQuarter
  | .first => .second
  | .second => .third
  | .third => .fourth
  | .fourth => .first

/-- Closed source-index ranges retain each quarter and both neighboring copies of its corners. -/
private def sourceRange (quarter : UnitCircuitQuarter) (count position : Nat) : Prop :=
  (match quarter with
  | .first => 0
  | .second => count
  | .third => 2 * count + 1
  | .fourth => 3 * count + 2) ≤ position ∧
  position ≤ (match quarter with
  | .first => count + 1
  | .second => 2 * count + 2
  | .third => 3 * count + 3
  | .fourth => 4 * count + 3)

/-- The selected original quarter rotation has a positive real projection at one scalar point. -/
private def rotationBound (quarter : UnitCircuitQuarter) (point : Canonical) : Prop :=
  (1 : Rational) ≤ (Quarter.unitCircuitRotation quarter * point).re

/-- Concatenation retains an indexed scalar property at its same actual offset.

The two supplied list pieces retain their original bounds and global
offset. A scalar index comparison reads the same left occurrence or
the same right occurrence after its exact prefix length.
-/
private theorem property_append (property : Canonical → Prop) (range : Nat → Prop)
    (offset : Nat) (left right : List Canonical)
    (first : ∀ index : Fin left.length, range (offset + index.val) → property (left.get index))
    (last : ∀ index : Fin right.length,
      range (offset + left.length + index.val) → property (right.get index))
    (index : Fin (left ++ right).length) (inside : range (offset + index.val)) :
    property ((left ++ right).get index) := by
  by_cases before : index.val < left.length
  · let original : Fin left.length := ⟨index.val, before⟩
    have reading : (left ++ right).get index = left.get original :=
      Append.getElem_append_left left right index.val before index.isLt
    exact Eq.mpr (congrArg property reading) (first original inside)
  · let originalValue := index.val - left.length
    have totalBound : index.val < left.length + right.length :=
      index.isLt.trans_eq (Append.length_append left right)
    have bound : originalValue < right.length := by
      change index.val - left.length < right.length
      omega0
    let original : Fin right.length := ⟨originalValue, bound⟩
    have shifted : index.val = left.length + original.val := by
      change index.val = left.length + (index.val - left.length)
      omega0
    have combinedBound : left.length + original.val < (left ++ right).length :=
      Eq.mp (congrArg (fun position : Nat => position < (left ++ right).length) shifted) index.isLt
    have reading : (left ++ right).get index = right.get original :=
      (_root_.getElem_congr
        (valid := fun entries : List Canonical => fun position : Nat => position < entries.length)
        (c := left ++ right) (d := left ++ right) (i := index.val) (j := left.length + original.val)
        rfl shifted index.isLt).trans
          (Append.getElem_append_right left right original.val bound combinedBound)
    have offsetRead : offset + index.val = offset + left.length + original.val :=
      (congrArg (fun value : Nat => offset + value) shifted).trans
        (Nat.add_assoc offset left.length original.val).symm
    exact Eq.mpr (congrArg property reading)
      (last original (Eq.mp (congrArg range offsetRead) inside))

/-- A singleton reads its same scalar value at its original offset. -/
private theorem property_singleton (property : Canonical → Prop) (range : Nat → Prop)
    (offset : Nat) (point : Canonical) (paid : range offset → property point)
    (index : Fin [point].length) (inside : range (offset + index.val)) : property ([point].get index) := by
  have zero : index.val = 0 := by
    have bound : index.val < 1 := index.isLt
    omega0
  have reading : [point].get index = point :=
    _root_.getElem_congr
      (valid := fun entries : List Canonical => fun position : Nat => position < entries.length)
      (c := [point]) (d := [point]) (i := index.val) (j := 0) rfl zero index.isLt
  have offsetRead : offset + index.val = offset :=
    (congrArg (fun value : Nat => offset + value) zero).trans (Nat.add_zero _)
  exact Eq.mpr (congrArg property reading) (paid (Eq.mp (congrArg range offsetRead) inside))

/-- A genuine original quarter source has its retained quarter-rotation bound. -/
private theorem point_rotation_bound (quarter : UnitCircuitQuarter)
    (degree : Data.Nat.Positive.RootDegree) (two : 2 ≤ degree.value)
    (index : Fin (Subdivision.unitCircuitStepCount degree two)) :
    rotationBound quarter (Point.unitCircuitPoint quarter degree two index.val) :=
  Point.unitCircuitRotatedPoint_real_ge_one quarter degree two (Nat.le_of_lt index.isLt)

/-- Two distinct indexed quarter ranges can share a genuine local source only at its zero clock.

The count, local index and range are scalar value arguments. The sixteen
finite quarter pairs are checked separately, retaining the strict local
source bound and the original positive subdivision count.
-/
private theorem quarter_entry_zero (quarter sourceQuarter : UnitCircuitQuarter) (count index : Nat)
    (positive : 0 < count) (bounded : index < count) (different : quarter ≠ sourceQuarter)
    (inside : sourceRange quarter count (sourceOffset sourceQuarter count + index)) : index = 0 := by
  cases quarter <;> cases sourceQuarter
  · exact (different rfl).elim
  ·
      dsimp only [sourceRange, sourceOffset] at inside
      rcases inside with ⟨lower, upper⟩
      omega0
  ·
      dsimp only [sourceRange, sourceOffset] at inside
      rcases inside with ⟨lower, upper⟩
      omega0
  ·
      dsimp only [sourceRange, sourceOffset] at inside
      rcases inside with ⟨lower, upper⟩
      omega0
  ·
      dsimp only [sourceRange, sourceOffset] at inside
      rcases inside with ⟨lower, upper⟩
      omega0
  · exact (different rfl).elim
  ·
      dsimp only [sourceRange, sourceOffset] at inside
      rcases inside with ⟨lower, upper⟩
      omega0
  ·
      dsimp only [sourceRange, sourceOffset] at inside
      rcases inside with ⟨lower, upper⟩
      omega0
  ·
      dsimp only [sourceRange, sourceOffset] at inside
      rcases inside with ⟨lower, upper⟩
      omega0
  ·
      dsimp only [sourceRange, sourceOffset] at inside
      rcases inside with ⟨lower, upper⟩
      omega0
  · exact (different rfl).elim
  ·
      dsimp only [sourceRange, sourceOffset] at inside
      rcases inside with ⟨lower, upper⟩
      omega0
  ·
      dsimp only [sourceRange, sourceOffset] at inside
      rcases inside with ⟨lower, upper⟩
      omega0
  ·
      dsimp only [sourceRange, sourceOffset] at inside
      rcases inside with ⟨lower, upper⟩
      omega0
  ·
      dsimp only [sourceRange, sourceOffset] at inside
      rcases inside with ⟨lower, upper⟩
      omega0
  · exact (different rfl).elim

/-- The original corner scalar pays every indexed quarter range containing its same source offset.

Closed rotation comparisons are separate from incompatible natural
ranges. No quarter point program or dependent index is unfolded here.
-/
private theorem quarter_corner_bound (quarter sourceQuarter : UnitCircuitQuarter) (count : Nat)
    (positive : 0 < count) (inside : sourceRange quarter count (sourceOffset sourceQuarter count)) :
    rotationBound quarter (unitCircuitMultiplier sourceQuarter) := by
  cases quarter <;> cases sourceQuarter
  · unfold rotationBound
    decide
  · unfold rotationBound
    decide
  · exfalso
    dsimp only [sourceRange, sourceOffset] at inside
    rcases inside with ⟨lower, upper⟩
    omega0
  · exfalso
    dsimp only [sourceRange, sourceOffset] at inside
    rcases inside with ⟨lower, upper⟩
    omega0
  · exfalso
    dsimp only [sourceRange, sourceOffset] at inside
    rcases inside with ⟨lower, upper⟩
    omega0
  · unfold rotationBound
    decide
  · unfold rotationBound
    decide
  · exfalso
    dsimp only [sourceRange, sourceOffset] at inside
    rcases inside with ⟨lower, upper⟩
    omega0
  · exfalso
    dsimp only [sourceRange, sourceOffset] at inside
    rcases inside with ⟨lower, upper⟩
    omega0
  · exfalso
    dsimp only [sourceRange, sourceOffset] at inside
    rcases inside with ⟨lower, upper⟩
    omega0
  · unfold rotationBound
    decide
  · unfold rotationBound
    decide
  · unfold rotationBound
    decide
  · exfalso
    dsimp only [sourceRange, sourceOffset] at inside
    rcases inside with ⟨lower, upper⟩
    omega0
  · exfalso
    dsimp only [sourceRange, sourceOffset] at inside
    rcases inside with ⟨lower, upper⟩
    omega0
  · unfold rotationBound
    decide

/-- An original genuine quarter entry satisfies every indexed range that can contain that occurrence.

The original quarter offset and bounded local index identify the same
source. Different compatible quarters meet only at a zero local clock;
that endpoint uses the original corner readback.
-/
private theorem quarter_entry_bound (quarter sourceQuarter : UnitCircuitQuarter)
    (degree : Data.Nat.Positive.RootDegree) (two : 2 ≤ degree.value)
    (index : Fin (Subdivision.unitCircuitStepCount degree two))
    (inside : sourceRange quarter (Subdivision.unitCircuitStepCount degree two)
      (sourceOffset sourceQuarter (Subdivision.unitCircuitStepCount degree two) + index.val)) :
    rotationBound quarter (Point.unitCircuitPoint sourceQuarter degree two index.val) := by
  let n := Subdivision.unitCircuitStepCount degree two
  have positive : 0 < n := Subdivision.unitCircuitStepCount_pos degree two
  have bounded : index.val < n := index.isLt
  change sourceRange quarter n (sourceOffset sourceQuarter n + index.val) at inside
  by_cases same : quarter = sourceQuarter
  · cases same
    exact point_rotation_bound quarter degree two index
  · have zero : index.val = 0 :=
      quarter_entry_zero quarter sourceQuarter n index.val positive bounded same inside
    have reading : Point.unitCircuitPoint sourceQuarter degree two index.val =
        unitCircuitMultiplier sourceQuarter :=
      (congrArg (Point.unitCircuitPoint sourceQuarter degree two) zero).trans
        (Point.quarter_zero sourceQuarter degree two)
    have offsetRead : sourceOffset sourceQuarter n + index.val = sourceOffset sourceQuarter n :=
      (congrArg (fun value : Nat => sourceOffset sourceQuarter n + value) zero).trans (Nat.add_zero _)
    have atCorner : sourceRange quarter n (sourceOffset sourceQuarter n) :=
      Eq.mp (congrArg (sourceRange quarter n) offsetRead) inside
    exact Eq.mpr (congrArg (rotationBound quarter) reading)
      (quarter_corner_bound quarter sourceQuarter n positive atCorner)

/-- Each explicit original join satisfies every indexed range containing its unchanged occurrence.

Finite quarter cases retain the same scalar corner and original offset.
Incompatible ranges are excluded by their natural bounds and the positive
original subdivision count.
-/
private theorem join_entry_bound (quarter sourceQuarter : UnitCircuitQuarter)
    (count : Nat) (positive : 0 < count)
    (inside : sourceRange quarter count (sourceOffset sourceQuarter count + count)) :
    rotationBound quarter (unitCircuitMultiplier (followingQuarter sourceQuarter)) := by
  cases quarter <;> cases sourceQuarter
  · unfold rotationBound
    decide
  · exfalso
    dsimp only [sourceRange, sourceOffset] at inside
    rcases inside with ⟨lower, upper⟩
    omega0
  · exfalso
    dsimp only [sourceRange, sourceOffset] at inside
    rcases inside with ⟨lower, upper⟩
    omega0
  · unfold rotationBound
    decide
  · unfold rotationBound
    decide
  · unfold rotationBound
    decide
  · exfalso
    dsimp only [sourceRange, sourceOffset] at inside
    rcases inside with ⟨lower, upper⟩
    omega0
  · exfalso
    dsimp only [sourceRange, sourceOffset] at inside
    rcases inside with ⟨lower, upper⟩
    omega0
  · exfalso
    dsimp only [sourceRange, sourceOffset] at inside
    rcases inside with ⟨lower, upper⟩
    omega0
  · unfold rotationBound
    decide
  · unfold rotationBound
    decide
  · exfalso
    dsimp only [sourceRange, sourceOffset] at inside
    rcases inside with ⟨lower, upper⟩
    omega0
  · exfalso
    dsimp only [sourceRange, sourceOffset] at inside
    rcases inside with ⟨lower, upper⟩
    omega0
  · exfalso
    dsimp only [sourceRange, sourceOffset] at inside
    rcases inside with ⟨lower, upper⟩
    omega0
  · unfold rotationBound
    decide
  · unfold rotationBound
    decide

/-- Reading a quarter source list preserves its original bounded ofFn index and original offset.

The original list readback transports its same bounded index. The scalar
offset equality changes only the displayed natural coordinate, before
the retained quarter-point bound is applied.
-/
private theorem quarter_list_bound (quarter sourceQuarter : UnitCircuitQuarter)
    (degree : Data.Nat.Positive.RootDegree) (two : 2 ≤ degree.value)
    (offset : Nat) (offsetRead : offset = sourceOffset sourceQuarter (Subdivision.unitCircuitStepCount degree two))
    (index : Fin (List.ofFn (fun index : Fin (Subdivision.unitCircuitStepCount degree two) =>
      (Vertex.unitCircuitVertex sourceQuarter degree two index.val).value)).length)
    (inside : sourceRange quarter (Subdivision.unitCircuitStepCount degree two) (offset + index.val)) :
    rotationBound quarter ((List.ofFn (fun index : Fin (Subdivision.unitCircuitStepCount degree two) =>
      (Vertex.unitCircuitVertex sourceQuarter degree two index.val).value)).get index) := by
  have bound : index.val < Subdivision.unitCircuitStepCount degree two :=
    index.isLt.trans_eq OfFn.Basic.length_ofFn
  let original : Fin (Subdivision.unitCircuitStepCount degree two) := ⟨index.val, bound⟩
  have reading := OfFn.Basic.getElem_ofFn
    (fun index : Fin (Subdivision.unitCircuitStepCount degree two) =>
      (Vertex.unitCircuitVertex sourceQuarter degree two index.val).value) original index.isLt
  exact Eq.mpr (congrArg (rotationBound quarter) reading)
    (quarter_entry_bound quarter sourceQuarter degree two original
      (Eq.mp (congrArg (fun value : Nat =>
        sourceRange quarter (Subdivision.unitCircuitStepCount degree two) (value + index.val)) offsetRead) inside))

/-- Reading a join singleton preserves the original source-list offset. -/
private theorem join_list_bound (quarter sourceQuarter : UnitCircuitQuarter)
    (degree : Data.Nat.Positive.RootDegree) (two : 2 ≤ degree.value)
    (offset : Nat) (offsetRead : offset =
      sourceOffset sourceQuarter (Subdivision.unitCircuitStepCount degree two) +
        Subdivision.unitCircuitStepCount degree two)
    (index : Fin [unitCircuitMultiplier (followingQuarter sourceQuarter)].length)
    (inside : sourceRange quarter (Subdivision.unitCircuitStepCount degree two) (offset + index.val)) :
    rotationBound quarter ([unitCircuitMultiplier (followingQuarter sourceQuarter)].get index) :=
  property_singleton (rotationBound quarter) (sourceRange quarter (Subdivision.unitCircuitStepCount degree two))
    offset _ (fun atOffset => join_entry_bound quarter sourceQuarter _
      (Subdivision.unitCircuitStepCount_pos degree two)
      (Eq.mp (congrArg (sourceRange quarter (Subdivision.unitCircuitStepCount degree two)) offsetRead) atOffset))
        index inside

/-- Each actual indexed quarter source remains in its original quarter-rotation strict real halfplane.

The exact original source-values word is consumed in its eight retained
quarter and singleton blocks. The closed index ranges include both real
corner occurrences; all scalar readings keep their original Fin index.
-/
theorem source_rotation_bound (quarter : UnitCircuitQuarter)
    (degree : Data.Nat.Positive.RootDegree) (two : 2 ≤ degree.value)
    (position : Fin (unitCircuitChain degree two).sourceVertices.length)
    (inside : let n := Subdivision.unitCircuitStepCount degree two
      (match quarter with
      | .first => 0
      | .second => n
      | .third => 2 * n + 1
      | .fourth => 3 * n + 2) ≤ position.val ∧
      position.val ≤ (match quarter with
      | .first => n + 1
      | .second => 2 * n + 2
      | .third => 3 * n + 3
      | .fourth => 4 * n + 3)) :
    (1 : Rational) ≤ (Quarter.unitCircuitRotation quarter *
      ((unitCircuitChain degree two).sourceVertices.get position).value).re := by
  let n := Subdivision.unitCircuitStepCount degree two
  let q1 := List.ofFn (fun index : Fin n => (Vertex.unitCircuitVertex .first degree two index.val).value)
  let q2 := List.ofFn (fun index : Fin n => (Vertex.unitCircuitVertex .second degree two index.val).value)
  let q3 := List.ofFn (fun index : Fin n => (Vertex.unitCircuitVertex .third degree two index.val).value)
  let q4 := List.ofFn (fun index : Fin n => (Vertex.unitCircuitVertex .fourth degree two index.val).value)
  let b1 := q1 ++ [unitCircuitMultiplier .second]
  let b2 := q2 ++ [unitCircuitMultiplier .third]
  let b3 := q3 ++ [unitCircuitMultiplier .fourth]
  let b4 := q4 ++ [unitCircuitMultiplier .first]
  let word := b1 ++ (b2 ++ (b3 ++ b4))
  let values := (unitCircuitChain degree two).sourceVertices.map (fun vertex : UnitVertex => vertex.value)
  have wordRead : values = word := unitCircuitChain_source_values degree two
  have l1 : q1.length = n := OfFn.Basic.length_ofFn
  have l2 : q2.length = n := OfFn.Basic.length_ofFn
  have l3 : q3.length = n := OfFn.Basic.length_ofFn
  have l4 : q4.length = n := OfFn.Basic.length_ofFn
  have length1 : b1.length = n + 1 :=
    (Append.length_append q1 [unitCircuitMultiplier .second]).trans
      (congrArg (fun size : Nat => size + 1) l1)
  have length2 : b2.length = n + 1 :=
    (Append.length_append q2 [unitCircuitMultiplier .third]).trans
      (congrArg (fun size : Nat => size + 1) l2)
  have length3 : b3.length = n + 1 :=
    (Append.length_append q3 [unitCircuitMultiplier .fourth]).trans
      (congrArg (fun size : Nat => size + 1) l3)
  have offset2 : 0 + b1.length = n + 1 := (Nat.zero_add _).trans length1
  have offset3 : 0 + b1.length + b2.length = 2 * n + 2 :=
    (congrArg₂ Nat.add offset2 length2).trans (by omega0 : n + 1 + (n + 1) = 2 * n + 2)
  have offset4 : 0 + b1.length + b2.length + b3.length = 3 * n + 3 :=
    (congrArg₂ Nat.add offset3 length3).trans (by omega0 : 2 * n + 2 + (n + 1) = 3 * n + 3)
  have paid1 : ∀ index : Fin b1.length, sourceRange quarter n (0 + index.val) →
      rotationBound quarter (b1.get index) :=
    property_append (rotationBound quarter) (sourceRange quarter n) 0 q1
      [unitCircuitMultiplier .second]
      (quarter_list_bound quarter .first degree two 0 rfl)
      (join_list_bound quarter .first degree two (0 + q1.length)
        (congrArg (fun size : Nat => 0 + size) l1))
  have paid2 : ∀ index : Fin b2.length, sourceRange quarter n ((0 + b1.length) + index.val) →
      rotationBound quarter (b2.get index) :=
    property_append (rotationBound quarter) (sourceRange quarter n) (0 + b1.length) q2
      [unitCircuitMultiplier .third]
      (quarter_list_bound quarter .second degree two (0 + b1.length) offset2)
      (join_list_bound quarter .second degree two ((0 + b1.length) + q2.length)
        (congrArg₂ Nat.add offset2 l2))
  have paid3 : ∀ index : Fin b3.length, sourceRange quarter n ((0 + b1.length + b2.length) + index.val) →
      rotationBound quarter (b3.get index) :=
    property_append (rotationBound quarter) (sourceRange quarter n) (0 + b1.length + b2.length) q3
      [unitCircuitMultiplier .fourth]
      (quarter_list_bound quarter .third degree two (0 + b1.length + b2.length) offset3)
      (join_list_bound quarter .third degree two ((0 + b1.length + b2.length) + q3.length)
        (congrArg₂ Nat.add offset3 l3))
  have paid4 : ∀ index : Fin b4.length, sourceRange quarter n ((0 + b1.length + b2.length + b3.length) + index.val) →
      rotationBound quarter (b4.get index) :=
    property_append (rotationBound quarter) (sourceRange quarter n) (0 + b1.length + b2.length + b3.length) q4
      [unitCircuitMultiplier .first]
      (quarter_list_bound quarter .fourth degree two (0 + b1.length + b2.length + b3.length) offset4)
      (join_list_bound quarter .fourth degree two ((0 + b1.length + b2.length + b3.length) + q4.length)
        (congrArg₂ Nat.add offset4 l4))
  have allWords : ∀ index : Fin word.length, sourceRange quarter n (0 + index.val) →
      rotationBound quarter (word.get index) :=
    property_append (rotationBound quarter) (sourceRange quarter n) 0 b1 (b2 ++ (b3 ++ b4)) paid1
      (property_append (rotationBound quarter) (sourceRange quarter n) (0 + b1.length) b2 (b3 ++ b4) paid2
        (property_append (rotationBound quarter) (sourceRange quarter n)
          (0 + b1.length + b2.length) b3 b4 paid3 paid4))
  have mappedBound : position.val < values.length :=
    position.isLt.trans_eq (Map.length_map (fun vertex : UnitVertex => vertex.value)
      (unitCircuitChain degree two).sourceVertices).symm
  let original : Fin word.length := ⟨position.val, mappedBound.trans_eq (congrArg List.length wordRead)⟩
  have valueRead : word.get original = ((unitCircuitChain degree two).sourceVertices.get position).value :=
    (_root_.getElem_congr
      (valid := fun entries : List Canonical => fun index : Nat => index < entries.length)
      (c := values) (d := word) (i := position.val) (j := position.val) wordRead rfl mappedBound).symm.trans
        (mapped_source_value (unitCircuitChain degree two).sourceVertices position mappedBound)
  change sourceRange quarter n position.val at inside
  have atWord : sourceRange quarter n (0 + original.val) :=
    Eq.mpr (congrArg (sourceRange quarter n) (Nat.zero_add original.val)) inside
  exact Eq.mp (congrArg (rotationBound quarter) valueRead) (allWords original atWord)

end Purelib.RootIsolation.Power.Unit.Circuit.Chain

end
