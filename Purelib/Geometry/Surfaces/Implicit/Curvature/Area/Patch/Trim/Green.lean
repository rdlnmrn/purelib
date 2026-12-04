module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Trim
public import Purelib.Geometry.Surfaces.Implicit.Graph.Connection.Chord.Fan
import Purelib.Geometry.Rational.Box.Gaussian.Corners

/-! # Source-tag Green comparison on a retained kept implicit graph area leaf -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.AreaLeaf

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian.Corners (sideStart sideStart_inside)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Surfaces.Implicit.Graph.FirstAxisConnection
  (RectangleCorners slopeTag chordPeriod triangleGreenAllowance)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {equation trim : Sparse Rational 3} {space : Space.Box} {normal : Fin 3}
  {patch : Patch equation space normal} {derivatives : DerivativeRanges equation space}
  {jet : PolynomialJet derivatives} {grid : Quadrature} {depth : Nat}

/-- Lift the actual four counterclockwise corner tags of the retained original leaf.

The existing graph lift uses the same patch and root depth as the
retained area tag. Each corner keeps its own original coordinate fiber.
-/
@[expose] public def greenCorners (leaf : AreaLeaf patch trim jet grid depth) : RectangleCorners patch leaf.cell :=
  let tag side : Box.PolynomialBoundary.Tagged leaf.cell :=
    ⟨sideStart leaf.cell side, sideStart_inside leaf.cell side⟩
  let base side : Point Rational := ⟨(tag side).point.re, (tag side).point.im⟩
  let inside side := contains_tag_of_refines patch leaf.height.nested (tag side)
  let lift side := patch.liftAt (base side) (inside side) depth
  ⟨lift 0, lift 1, lift 2, lift 3,
    patch.liftAt_project (base 0) (inside 0) depth, patch.liftAt_project (base 1) (inside 1) depth,
    patch.liftAt_project (base 2) (inside 2) depth, patch.liftAt_project (base 3) (inside 3) depth⟩

/-- The retained clipped area leaf is exactly its original jet value on a kept prism. -/
public theorem value_eq_fullTurn_of_kept (leaf : AreaLeaf patch trim jet grid depth)
    (kept : leaf.trimRange.range.upper ≤ 0) :
    leaf.value = jet.fullTurnValue normal grid leaf.height.point := by
  rw [leaf.value_eq, maskedValue, ite_eq_left]
  exact (leaf.trimRange.contains leaf.height.point_inside).2.trans kept

/-- Read the original four directed corner chords with the original auxiliary clock. -/
@[expose] public def greenBoundary (leaf : AreaLeaf patch trim jet grid depth)
    (corners : RectangleCorners patch leaf.cell) : Rational :=
  let slope := slopeTag derivatives normal
  corners.reading (fun first last => chordPeriod grid (slope first) (slope last))

/-- The exact nominal clipped-area reading of the original leaf has its original projected weight. -/
@[expose] public def greenArea (leaf : AreaLeaf patch trim jet grid depth) : Rational :=
  Box.Content.boxContent leaf.cell * leaf.value

/-- Use the original slope tags for each of the four paid triangle remainders. -/
public def greenAllowance (leaf : AreaLeaf patch trim jet grid depth) (corners : RectangleCorners patch leaf.cell) :
    Rational :=
  corners.reading (triangleGreenAllowance patch jet grid leaf.height.point)

/-- The actual nominal area of a kept leaf and its ordered corner slopes obey the local Green bound.

Regularity follows from the whole chart's original normal derivative
sign. The source Gaussian term is the cached kept mask coefficient at
its retained tag. The boundary uses the four original graph corner
lifts at the same depth.
-/
public theorem green_le (leaf : AreaLeaf patch trim jet grid depth) (kept : leaf.trimRange.range.upper ≤ 0) :
    Fraction.abs (leaf.greenBoundary leaf.greenCorners + leaf.greenArea) ≤
      leaf.greenAllowance leaf.greenCorners := by
  unfold greenBoundary greenArea greenAllowance
  rw [leaf.value_eq_fullTurn_of_kept kept]
  have ambient := leaf.height.region_refines.contains leaf.height.point_inside
  have regular : (PolynomialJet.gradient derivatives normal leaf.height.point).s ≠ 0 := by
    rw [PolynomialJet.gradient_pivot]
    exact patch.orientation.ne_zero ((patch.tests.secants normal).derivative_contains ambient)
  exact leaf.greenCorners.boundaryPeriod_add_fullTurn_le jet grid leaf.height.point regular

set_option genInjectivity false in
/-- The exact observed corner lifts, boundary period, and allowance on a kept area leaf. -/
public structure GreenComparison (leaf : AreaLeaf patch trim jet grid depth) where
  /-- The four actual lifted corner tags. -/
  corners : RectangleCorners patch leaf.cell
  /-- The original leaf determines these exact lifts. -/
  corners_eq : corners = leaf.greenCorners
  /-- The retained directed boundary period. -/
  boundary : Rational
  /-- The cached boundary period uses the displayed original lifts. -/
  boundary_eq : boundary = leaf.greenBoundary corners
  /-- The computed allowance on the same tags. -/
  fee : Rational
  /-- The fee uses the actual slope, area retag and auxiliary errors. -/
  fee_eq : fee = leaf.greenAllowance corners
  /-- The valid comparison keeps the original cached area. -/
  bound : Fraction.abs (boundary + leaf.greenArea) ≤ fee

set_option genInjectivity false in
/-- The local scheduler retains the computed comparison even when its payment exceeds the request.

A leaf without checked kept-mask evidence reports its original positive
trim-range endpoint. A completed comparison supplies the exact request
relation with the same retained readings and fee.
-/
public inductive GreenPayment (leaf : AreaLeaf patch trim jet grid depth) (budget : Rational) where
  /-- The retained enclosure does not certify the whole leaf kept. -/
  | unresolvedMask (positiveUpper : 0 < leaf.trimRange.range.upper)
  /-- The exact nominal leaf and its observed boundary are paid for the request. -/
  | paid (saved : leaf.GreenComparison) (fits : saved.fee ≤ budget)
  /-- The computed allowance exceeds the requested budget at this depth. -/
  | unresolvedBudget (saved : leaf.GreenComparison) (exceeds : budget < saved.fee)

/-- Check the actual kept mask and compute a finite local Green comparison once. -/
public def payGreen (leaf : AreaLeaf patch trim jet grid depth) (budget : Rational) : leaf.GreenPayment budget :=
  if kept : leaf.trimRange.range.upper ≤ 0 then
    let corners := leaf.greenCorners
    let boundary := leaf.greenBoundary corners
    let fee := leaf.greenAllowance corners
    let saved : leaf.GreenComparison := ⟨corners, rfl, boundary, rfl, fee, rfl, leaf.green_le kept⟩
    if requested : fee ≤ budget then .paid saved requested
    else .unresolvedBudget saved (Arithmetic.lt_of_not_ge_direct requested)
  else .unresolvedMask (Arithmetic.lt_of_not_ge_direct kept)

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.AreaLeaf
