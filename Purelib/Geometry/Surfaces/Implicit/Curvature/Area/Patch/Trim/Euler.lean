module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.AreaCover
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureCycleTerminal
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Endpoint.Polygon
public import Purelib.Approximation.Gaussian.Observation.Transcript
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin.Check
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Tactic.Ring

/-! # Squared-error comparison of the original finite trimmed readings and their projected Euler count -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Fin (Check)
open Purelib.Data.Fin.Bijection (Orbit)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Polygon.Vertical (Region)
open Purelib.Integration (weightedEvaluation)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Boundary (AreaCover ReadingRequest)

variable {equation trim : Sparse Rational 3} {ambient : Box} {normal : Fin 3}
variable {patch : Patch equation ambient normal} {first : DerivativeRanges equation ambient}
variable {jet : PolynomialJet first} {grid : Quadrature} {depth : Nat} {mesh : Mesh patch.parameterBox}
variable {count : Nat} {bank : Fin count → ChartArc equation trim} {attempts : FaceAttempts bank}
variable {closed : ClosedBank attempts} {start : Fin count} {orbit : Orbit closed.permutation start}
variable {request : ∀ position : Fin orbit.length, ReadingRequest (bank (orbit.node position)).patch trim}
variable {observed : BoundaryObservation orbit request}
variable {area : AreaReading patch trim jet grid depth mesh}

/-- The actual projected region supplies the original independent Euler value in full-turn units. -/
public def projectedEuler (region : Region [closed.keptPolygon orbit]) : Rational :=
  (region.triangles.mesh.triangulation.eulerCharacteristic : Rational)

/-- Read the same independent polygon Euler count in canonical rational full turns. -/
public theorem projectedEuler_read (region : Region [closed.keptPolygon orbit]) :
    projectedEuler region = (region.triangles.mesh.triangulation.eulerCharacteristic : Rational) := (rfl)

set_option genInjectivity false in
/-- A finite Euler comparison retains its exact covered area, closed boundary and independently sewn polygon.

The error bound pays for any allowed area value in the same original
cells and any completed finite terminal quadrature on the same arcs.
The central boundary quadrature and period grid are the retained ones.
-/
public structure FiniteEulerComparison (area : AreaReading patch trim jet grid depth mesh)
    (boundary : BoundaryTotal observed) (region : Region [closed.keptPolygon orbit]) where
  /-- The original trimmed area cells cover these same original boundary charts. -/
  cover : AreaCover area bank
  /-- The original supplied chart bank belongs entirely to the selected closed orbit. -/
  whole : ∀ index : Fin count, index ∈ orbit.nodes
  /-- Every original boundary request uses the same rational period grid as the area. -/
  period_eq : ∀ position : Fin orbit.length, (request position).period = grid
  /-- The full-turn error bound with the original area and terminal allowances. -/
  radius : Rational
  /-- Its three terms come from the same retained readings and independent topology. -/
  radius_eq : radius =
    Fraction.abs (area.value + boundary.terms.geodesic - projectedEuler region) +
      area.enclosure.width + boundary.terminalGeodesic

set_option genInjectivity false in
/-- A comparison retains the original uncovered orbit occurrence or its actual squared-error decision. -/
public inductive FiniteEulerOutcome (area : AreaReading patch trim jet grid depth mesh)
    (boundary : BoundaryTotal observed) (region : Region [closed.keptPolygon orbit]) (accuracy : Request) where
  /-- An original chart index does not belong to the selected closed component. -/
  | incompleteOrbit (index : Fin count) (outside : index ∉ orbit.nodes)
  /-- The original finite signed readings and their allowances pay the given request. -/
  | paid (result : FiniteEulerComparison area boundary region) (within : result.radius ^ 2 < accuracy.targetSq)
  /-- The original finite readings leave the requested squared inequality unpaid. -/
  | inconclusive (result : FiniteEulerComparison area boundary region)
      (outside : ¬ result.radius ^ 2 < accuracy.targetSq)

/-- Check the whole original orbit and compare its original readings with the actual independent Euler count. -/
public def checkFiniteEuler (cover : AreaCover area bank) (boundary : BoundaryTotal observed)
    (period_eq : ∀ position : Fin orbit.length, (request position).period = grid)
    (region : Region [closed.keptPolygon orbit]) (accuracy : Request) :
    FiniteEulerOutcome area boundary region accuracy :=
  let decided (index : Fin count) : Decidable (index ∈ orbit.nodes) :=
    @Purelib.Data.List.Membership.decideEq (Fin count) (instDecidableEqFin count) index orbit.nodes
  match @Check.check count (fun index => index ∈ orbit.nodes) decided with
  | .invalid index outside => .incompleteOrbit index outside
  | .valid whole =>
    let radius := Fraction.abs (area.value + boundary.terms.geodesic - projectedEuler region) +
      area.enclosure.width + boundary.terminalGeodesic
    let result : FiniteEulerComparison area boundary region := ⟨cover, whole, period_eq, radius, rfl⟩
    if within : result.radius ^ 2 < accuracy.targetSq then .paid result within
    else .inconclusive result within

namespace FiniteEulerComparison

variable {boundary : BoundaryTotal observed} {region : Region [closed.keptPolygon orbit]}

/-- Every admissible original area choice and original completed terminal reading stays in the checked radius. -/
public theorem gap_le (result : FiniteEulerComparison area boundary region)
    (areaTag : AreaLeaf patch trim jet grid depth → Rational)
    (areaPaid : ∀ row ∈ area.cells, row.item.range.Contains (areaTag row.item))
    (tails : TerminalReadings orbit request) :
    Fraction.abs (weightedEvaluation areaTag area.cells + boundary.terms.geodesic +
      (sumFin fun position => (tails position).terms.geodesic) - projectedEuler region) ≤ result.radius := by
  let interior := weightedEvaluation areaTag area.cells
  let terminal := sumFin fun position => (tails position).terms.geodesic
  let euler := projectedEuler region
  let central := boundary.terms.geodesic
  have areaBound := area.abs_sub_value_le areaTag areaPaid
  have terminalBound := (boundary.terminalTotals_le tails).1
  rw [result.radius_eq]
  calc
    _ = Fraction.abs ((area.value + central - euler) + ((interior - area.value) + terminal)) := by
      apply congrArg Fraction.abs
      change interior + central + terminal - euler =
        (area.value + central - euler) + ((interior - area.value) + terminal)
      ring1
    _ ≤ Fraction.abs (area.value + central - euler) +
        (Fraction.abs (interior - area.value) + Fraction.abs terminal) :=
      (Bounds.Abs.abs_add_le_direct _ _).trans
        (Arithmetic.add_le_add_direct le_rfl (Bounds.Abs.abs_add_le_direct _ _))
    _ ≤ _ := (Arithmetic.add_le_add_direct le_rfl
      (Arithmetic.add_le_add_direct areaBound terminalBound)).trans_eq (by ring1)

/-- The original finite signed comparison meets its squared request with both allowances included. -/
public theorem squared_lt (result : FiniteEulerComparison area boundary region)
    (accuracy : Request) (within : result.radius ^ 2 < accuracy.targetSq)
    (areaTag : AreaLeaf patch trim jet grid depth → Rational)
    (areaPaid : ∀ row ∈ area.cells, row.item.range.Contains (areaTag row.item))
    (tails : TerminalReadings orbit request) :
    (weightedEvaluation areaTag area.cells + boundary.terms.geodesic +
      (sumFin fun position => (tails position).terms.geodesic) - projectedEuler region) ^ 2 < accuracy.targetSq := by
  have distance := result.gap_le areaTag areaPaid tails
  have nonneg := Arithmetic.abs_nonneg_direct
    (weightedEvaluation areaTag area.cells + boundary.terms.geodesic +
      (sumFin fun position => (tails position).terms.geodesic) - projectedEuler region)
  have paid := Bounds.Square.sq_le_sq_of_nonneg distance nonneg (nonneg.trans distance)
  rw [Bounds.Abs.abs_sq_direct] at paid
  exact paid.trans_lt within

end FiniteEulerComparison

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank
