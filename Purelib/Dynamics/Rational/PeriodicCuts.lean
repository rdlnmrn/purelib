module

public import Purelib.RootIsolation.Sturm.Cut.Basic
public import Purelib.Dynamics.Rational.OrbitBracket
public import Purelib.Dynamics.Rational.AlgebraicOrbit
public import Purelib.LinearAlgebra.SpectralFlow.Scalar.Algebraic
public import Purelib.Polynomial.Dense.Rational.Composition
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Algebraic periodic points and exact multiplier classifications for polynomial maps. -/

public section

namespace Purelib.Dynamics.Rational.PeriodicCuts

open Purelib.Data.Rat
open Purelib.Data.Function (iterateMap iterateMap_add)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Composition (compose)
open Purelib.Polynomial.Dense.Rational.CauchyIndex (RootSign)
open Purelib.Algebra.Galois
open Purelib.RootIsolation.Sturm.Cut (SingletonCut)
open Purelib.LinearAlgebra.SpectralFlow.Scalar
open Covering (iterPoly polyX)
open OrbitBracket (returnPoly)

/-- Evaluating a rational polynomial composition equals composing the evaluations in any ring extension. -/
theorem evalPolyRing_compose {K : Type*} [CommRing K] (φ : RingMap Fraction.Rational K)
    (f g : CoordinatePolynomial) (x : K) :
    evalPolyRing φ (compose f g) x = evalPolyRing φ f (evalPolyRing φ g x) := by
  let step (a : CoordinatePolynomial) (b : Fraction.Rational) := a * g + DensePolynomial.constant b
  have fold : ∀ (cs : List Fraction.Rational) (a : CoordinatePolynomial), evalPolyRing φ (cs.foldl step a) x =
      (cs.map φ.toFun).foldl (fun v b => v * evalPolyRing φ g x + b) (evalPolyRing φ a x) := by
    intro cs
    induction cs with
    | nil => intro a; rfl
    | cons b rest ih =>
      intro a
      change evalPolyRing φ (rest.foldl step (a * g + DensePolynomial.constant b)) x = _
      rw [ih, evalPolyRing_add charZero_rational, evalPolyRing_mul charZero_rational, evalPolyRing_constant]
      rfl
  change evalPolyRing φ (f.coeffs.foldl step 0) x = _
  rw [fold, evalPolyRing_zero]
  rfl

private theorem eval_x {K : Type*} [CommRing K] (φ : RingMap Fraction.Rational K) (x : K) :
    evalPolyRing φ polyX x = x := by
  change (0 * x + φ.toFun 1) * x + φ.toFun 0 = x
  rw [φ.map_zero, φ.map_one]
  ring1

/-- The rational iterate polynomial represents the actual iterate in each coefficient extension. -/
theorem eval_iterate {K : Type} [CommRing K] (φ : RingMap Fraction.Rational K)
    (f : CoordinatePolynomial) (k : Nat) (x : K) :
    evalPolyRing φ (iterPoly f k) x = iterateMap (evalPolyRing φ f) k x := by
  induction k with
  | zero => exact eval_x φ x
  | succ k ih =>
    change evalPolyRing φ (compose f (iterPoly f k)) x = _
    rw [evalPolyRing_compose, ih]
    exact (iterateMap_add (evalPolyRing φ f) k 1 x).symm

/-- A return-polynomial zero is exactly a fixed point of the specified iterate. -/
theorem return_iff {K : Type} [CommRing K] (φ : RingMap Fraction.Rational K)
    (f : CoordinatePolynomial) (k : Nat) (x : K) :
    evalPolyRing φ (returnPoly f k) x = 0 ↔ iterateMap (evalPolyRing φ f) k x = x := by
  rw [returnPoly, evalPolyRing_sub charZero_rational, eval_iterate, eval_x]
  exact ⟨Purelib.Algebra.Group.eq_of_sub_eq_zero, fun eq => (congrArg (· - x) eq).trans (sub_self _)⟩

/-- Squared return multiplier minus one; its sign classifies stability without an absolute value or a square root. -/
def multiplierTest (f : CoordinatePolynomial) (k : Nat) : CoordinatePolynomial :=
  let d := Derivative.derivative (iterPoly f k)
  d * d - DensePolynomial.constant 1

set_option genInjectivity false in
/-- A return cut and the cached sign of its squared multiplier relative to one. -/
structure ReturnCut (f : CoordinatePolynomial) (k : Nat) where
  /-- The return-polynomial zero with its multiplicity. -/
  event : AlgebraicEvent (returnPoly f k)
  /-- Negative, positive and zero mean attracting, repelling and neutral, respectively. -/
  stability : RootSign
  /-- The stored stability is the exact query on the return cut. -/
  stability_eq : stability = event.toCut.evalSign (multiplierTest f k)

constructive_injectivity ReturnCut

namespace ReturnCut

variable {f : CoordinatePolynomial} {k : Nat} (c : ReturnCut f k)

/-- Every realization returns after the indicated number of iterations. -/
theorem returns (r : c.event.toCut.Root) : iterateMap (evalPolyRing r.embedding.ringMap f) k r.point = r.point :=
  (return_iff _ f k r.point).mp r.is_root

/-- Shared multiplier-stability transfer from `evalSign (multiplierTest f k)` on any return cut. -/
private theorem stability_spec_of_cut {f : CoordinatePolynomial} {k : Nat} (cut : SingletonCut)
    (r : cut.Root) :
    let m := evalPolyRing r.embedding.ringMap (Derivative.derivative (iterPoly f k)) r.point
    match cut.evalSign (multiplierTest f k) with
    | .negative => r.order.Lt (m * m) 1
    | .zero => m * m = 1
    | .positive => r.order.Lt 1 (m * m) := by
  intro m
  have spec := cut.evalSign_spec (multiplierTest f k) r
  have value : evalPolyRing r.embedding.ringMap (multiplierTest f k) r.point = m * m - 1 := by
    rw [multiplierTest, evalPolyRing_sub charZero_rational, evalPolyRing_mul charZero_rational,
      evalPolyRing_constant, r.embedding.ringMap.map_one]
  cases h : cut.evalSign (multiplierTest f k) <;> rw [h] at spec
  · change r.order.Pos (-evalPolyRing r.embedding.ringMap (multiplierTest f k) r.point) at spec
    rwa [value, show -(m * m - 1) = 1 - m * m by ring1] at spec
  · exact Purelib.Algebra.Group.eq_of_sub_eq_zero (value.symm.trans spec)
  · change r.order.Pos (evalPolyRing r.embedding.ringMap (multiplierTest f k) r.point) at spec
    rwa [value] at spec

/-- The cached tag compares the squared multiplier with one in the original ordered extension. -/
theorem stability_spec (r : c.event.toCut.Root) :
    let m := evalPolyRing r.embedding.ringMap (Derivative.derivative (iterPoly f k)) r.point
    match c.stability with
    | .negative => r.order.Lt (m * m) 1
    | .zero => m * m = 1
    | .positive => r.order.Lt 1 (m * m) := by
  rw [c.stability_eq]
  exact stability_spec_of_cut c.event.toCut r

/-- Shared least-period transfer for any singleton cut of a return polynomial. -/
private theorem cutExactPeriod_spec {f : CoordinatePolynomial} {k : Nat} (cut : SingletonCut)
    (r : cut.Root) :
    decide (∀ d : Fin (k - 1), cut.evalSign (returnPoly f (d.val + 1)) ≠ .zero) = true ↔
      ∀ d : Fin (k - 1), iterateMap (evalPolyRing r.embedding.ringMap f) (d.val + 1) r.point ≠ r.point := by
  have reads (d : Fin (k - 1)) := (cut.evalSign_eq_zero_iff (returnPoly f (d.val + 1)) r).trans
    (return_iff _ f _ r.point)
  exact ⟨fun h d eq => of_decide_eq_true h d ((reads d).mpr eq),
    fun h => decide_eq_true (fun d eq => h d ((reads d).mp eq))⟩

/-- Decide whether the period is least by excluding all earlier positive returns on the same cut. -/
def exactPeriod : Bool :=
  decide (∀ d : Fin (k - 1), c.event.toCut.evalSign (returnPoly f (d.val + 1)) ≠ .zero)

/-- Least-period filtering excludes precisely the positive earlier iterates fixing this realization. -/
theorem exactPeriod_spec (r : c.event.toCut.Root) : c.exactPeriod = true ↔
    ∀ d : Fin (k - 1), iterateMap (evalPolyRing r.embedding.ringMap f) (d.val + 1) r.point ≠ r.point :=
  cutExactPeriod_spec c.event.toCut r

/-- Every fixed point (`k = 1`) has least period one. -/
theorem exactPeriod_one (c : ReturnCut f 1) : c.exactPeriod = true :=
  decide_eq_true (fun d => Fin.elim0 d)

/-- Build an `AlgebraicOrbit.Orbit` from a return cut when supplied with a positive period and
minimality certificate. -/
def toOrbit (pos : 0 < k) (itinerary : Option (AlgebraicOrbit.Itinerary f k c.event.cell.interval))
    (minimality : AlgebraicOrbit.Minimality f k c.event.cell.interval itinerary) :
    AlgebraicOrbit.Orbit f k where
  periodPos := pos
  interval := c.event.cell.interval
  lowerClear := c.event.toCut.lowerClear
  upperClear := c.event.toCut.upperClear
  rootCount := c.event.toCut.singleton
  itinerary := itinerary
  minimality := minimality

end ReturnCut

/-- Convert an `AlgebraicOrbit.Orbit` directly into a `SingletonCut` of its return polynomial. -/
def orbitToSingletonCut {f : CoordinatePolynomial} {k : Nat} (orbit : AlgebraicOrbit.Orbit f k) :
    SingletonCut where
  poly := returnPoly f k
  cell := ⟨orbit.interval, by
    have hLe : orbit.interval.lower ≤ orbit.interval.upper := orbit.interval.valid
    refine ⟨hLe, fun hGe => ?_⟩
    have hEq : orbit.interval.lower = orbit.interval.upper :=
      Fraction.Order.Basic.le_antisymm _ _ hLe hGe
    have hZero : Purelib.RootIsolation.Sturm.Count.Basic.sturmRootCount2 (returnPoly f k)
        orbit.interval.lower orbit.interval.upper = 0 := by
      rw [hEq]; exact Purelib.RootIsolation.Sturm.Count.Basic.sturmRootCount2_refl _ _
    have hTwo : Purelib.RootIsolation.Sturm.Count.Basic.sturmRootCount2 (returnPoly f k)
        orbit.interval.lower orbit.interval.upper = 2 := orbit.rootCount
    exact (by decide : (0 : Int) ≠ 2) (hZero.symm.trans hTwo)⟩
  lowerClear := orbit.lowerClear
  upperClear := orbit.upperClear
  singleton := orbit.rootCount

/-- Total, exception-free multiplier stability classification of an `AlgebraicOrbit.Orbit`
via Sturm–Tarski sign query on `multiplierTest f k = ((f^[k])')² - 1`. -/
def orbitStability {f : CoordinatePolynomial} {k : Nat} (orbit : AlgebraicOrbit.Orbit f k) : RootSign :=
  (orbitToSingletonCut orbit).evalSign (multiplierTest f k)

/-- `orbitStability` compares the squared return multiplier with one in every finite ordered
extension realization of `orbit`. -/
theorem orbitStability_spec {f : CoordinatePolynomial} {k : Nat} (orbit : AlgebraicOrbit.Orbit f k)
    (r : (orbitToSingletonCut orbit).Root) :
    let m := evalPolyRing r.embedding.ringMap (Derivative.derivative (iterPoly f k)) r.point
    match orbitStability orbit with
    | .negative => r.order.Lt (m * m) 1
    | .zero => m * m = 1
    | .positive => r.order.Lt 1 (m * m) :=
  ReturnCut.stability_spec_of_cut (orbitToSingletonCut orbit) r

/-- Total least-period test for an `AlgebraicOrbit.Orbit` via Sturm–Tarski queries. -/
def orbitExactPeriod {f : CoordinatePolynomial} {k : Nat} (orbit : AlgebraicOrbit.Orbit f k) : Bool :=
  decide (∀ d : Fin (k - 1), (orbitToSingletonCut orbit).evalSign (returnPoly f (d.val + 1)) ≠ .zero)

/-- `orbitExactPeriod` holds precisely when no positive earlier iterate fixes the realization. -/
theorem orbitExactPeriod_spec {f : CoordinatePolynomial} {k : Nat} (orbit : AlgebraicOrbit.Orbit f k)
    (r : (orbitToSingletonCut orbit).Root) :
    orbitExactPeriod orbit = true ↔
      ∀ d : Fin (k - 1), iterateMap (evalPolyRing r.embedding.ringMap f) (d.val + 1) r.point ≠ r.point :=
  ReturnCut.cutExactPeriod_spec (orbitToSingletonCut orbit) r

set_option genInjectivity false in
/-- All fixed points of an iterate on a regular interval, in increasing order, with their multipliers classified. -/
structure Inventory (f : CoordinatePolynomial) (k : Nat) (cell : Interval.Proper.Cell) where
  /-- Complete algebraic inventory of the return polynomial. -/
  source : AlgebraicInventory (returnPoly f k) cell
  /-- Classified distinct return cuts. -/
  cuts : List (ReturnCut f k)
  /-- Every original event occurs exactly once, in its original order. -/
  events_eq : cuts.map ReturnCut.event = source.events

constructive_injectivity Inventory

namespace Inventory

/-- The number of listed return cuts matches half the doubled Sturm count of the return polynomial. -/
theorem count {f : CoordinatePolynomial} {k : Nat} {cell : Interval.Proper.Cell} (inv : Inventory f k cell) :
    Purelib.RootIsolation.Sturm.Count.Basic.cellCount2 (returnPoly f k) cell = inv.cuts.length + inv.cuts.length := by
  have len : inv.cuts.length = inv.source.events.length := by
    rw [← Purelib.Data.List.Map.length_map ReturnCut.event inv.cuts, inv.events_eq]
  rw [len]
  exact inv.source.count

/-- Every algebraic periodic point in the cell lies strictly inside a listed return cut. -/
theorem covers {f : CoordinatePolynomial} {k : Nat} {cell : Interval.Proper.Cell} (inv : Inventory f k cell)
    (r : RationalOrderedRoot (returnPoly f k) cell.interval.lower cell.interval.upper) :
    ∃ c ∈ inv.cuts, r.order.Lt (r.embedding.ringMap.toFun c.event.cell.interval.lower) r.point ∧
      r.order.Lt r.point (r.embedding.ringMap.toFun c.event.cell.interval.upper) := by
  obtain ⟨e, em, inside⟩ := inv.source.covers r
  rw [← inv.events_eq] at em
  obtain ⟨c, cm, rfl⟩ := Purelib.Data.List.Map.mem_map.mp em
  exact ⟨c, cm, inside⟩

end Inventory

/-- Isolate all returns using only clearance of the return polynomial itself.
The multiplier may be neutral anywhere, including identically. -/
def build (f : CoordinatePolynomial) (k : Nat) (cell : Interval.Proper.Cell)
    (lo : (returnPoly f k).eval cell.interval.lower ≠ 0) (hi : (returnPoly f k).eval cell.interval.upper ≠ 0) :
    Inventory f k cell := by
  let inv := algebraicInventory _ cell lo hi
  let query := multiplierTest f k
  let row (e : AlgebraicEvent (returnPoly f k)) : ReturnCut f k := ⟨e, e.toCut.evalSign query, rfl⟩
  refine ⟨inv, inv.events.map row, ?_⟩
  rw [Purelib.Data.List.Map.map_map]
  exact Purelib.Data.List.Map.map_id _

end Purelib.Dynamics.Rational.PeriodicCuts

end
