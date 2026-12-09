module

public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word.Clock
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Nat.List.Maximum
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # One rational tagged clock for a finite family of original closed source words -/

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords.WordInputs

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List
open Purelib.Data.Nat.List.Maximum (listMaximum member_le_listMaximum)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords.WordInputs
  (Preparation)

open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {Label Component : Type}

/-- Allocate one positive share per component, including the empty inventory. -/
private def componentRadius (components : List Component) (radius : Rational) : Rational :=
  radius / ((components.length : Rational) + 1)

/-- Component count plus one is strictly positive. -/
private theorem componentDivisor_pos (components : List Component) :
    0 < (components.length : Rational) + 1 :=
  Arithmetic.add_pos_of_nonneg_of_pos_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
    (by decide +kernel)

/-- The finite component allowance fits inside the original one. -/
private theorem componentRadius_paid (components : List Component) (radius : Rational) (positive : 0 < radius) :
    (components.length : Rational) * componentRadius components radius ≤ radius := by
  have divisorPositive := componentDivisor_pos components
  have sharePositive := Field.div_pos_direct positive divisorPositive
  let count : Rational := components.length
  have enlarged : count ≤ count + 1 := (show count = count + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (Basic.le_refl _) (by decide +kernel))
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct enlarged sharePositive.le).trans_eq (by
    change (count + 1) * (radius / (count + 1)) = radius
    rw [Fraction.Field.mul_comm]
    exact Fraction.Field.div_mul_cancel_of_ne radius _ divisorPositive.ne')

/-- Select a common rational-period grid depth from the original signed component charges. -/
public def componentsPeriodDepth (components : List Component) (canonical : Source 1)
    (charge : Component → Int) (radius : Rational) : Nat :=
  let share := componentRadius components radius
  listMaximum (components.map fun component => Preparation.periodGridDepth canonical (charge component) (share / 2))

/-- A fold with the same signed counts distributes over the common rational period. -/
private theorem cast_count_sum {Label : Type} (charge : Label → Int) (period : Rational)
    (components : List Label) :
    (components.map fun item => (charge item : Rational) * period).sum =
      (((components.map charge).foldl Int.add 0 : Int) : Rational) * period := by
  rw [Purelib.Data.List.Fold.int_foldl_add, Int.zero_add, Rat.Linear.sum_mul_right]
  apply congrArg (· * period)
  induction components with
  | nil => rfl
  | cons item rest retained =>
    change (charge item : Rational) + (rest.map fun next => (charge next : Rational)).sum =
      ((charge item + (rest.map charge).foldr Int.add 0 : Int) : Rational)
    rw [Purelib.Algebra.Ring.IntCast.add, retained]

/-- Select a tagged clock for these actual words using their retained signed period comparisons.

The per-component preparations consume the same elected rational frame,
canonical reference, and original chronological labels. The output controls
the raw signed reading of their concatenation on every later tagged grid.
-/
@[noinline] public def componentsClockCutoff (components : List Component) (word : Component → List Label)
    {curves : Label → RationalCurve} (roots : ∀ item : Label, Prepared (curves item) 0 1)
    (scans : ∀ item, Comparison (roots item).edge 1) (canonical : Source 1)
    (period : CoherentNamed × GeometricApproximation) (charge : Component → Int)
    (entry : ∀ component,
      (actual : Preparation (fun index => roots ((word component).get index))
        (fun index => scans ((word component).get index)) canonical period) ×
      NamedEquivalent actual.whole.value.name (Additive.Multiple.intMultiple (charge component) period.1).name)
    (grid : QuarterPeriod.Quadrature) (radius : Rational) (positive : 0 < radius)
    (periodFiner : componentsPeriodDepth components canonical charge radius ≤ grid.depth) :
    {depth : Nat // ∀ clock : QuarterPeriod.Quadrature, depth ≤ clock.depth →
      let exterior := components.flatMap word
      Fraction.abs ((exterior.map (fun item => Cell.taggedReading clock.cells
        (fun time => ((roots item).turningCoefficient 1 time).re))).sum -
        (((components.map charge).foldl Int.add 0 : Int) : Rational) * (4 * grid.read 1)) ≤ radius} := by
  let share := componentRadius components radius
  have sharePositive : 0 < share := Field.div_pos_direct positive (componentDivisor_pos components)
  let componentCutoff (component : Component) :=
    (entry component).1.taggedPeriodClockCutoff (charge component) (entry component).2 share sharePositive
  let depths := components.map (fun component => (componentCutoff component).val)
  refine ⟨listMaximum depths, ?_⟩
  intro clock finer
  let read (item) := Cell.taggedReading clock.cells
    (fun time => ((roots item).turningCoefficient 1 time).re)
  let measured (component : Component) :=
    ((word component).map read).sum
  let expected (component : Component) := (charge component : Rational) * (4 * grid.read 1)
  have localPaid (component : Component) (member : component ∈ components) :
      Fraction.abs (measured component - expected component) ≤ share := by
    have periodDepth : Preparation.periodGridDepth canonical (charge component) (share / 2) ≤ grid.depth :=
      (member_le_listMaximum _ _ (Map.mem_map_of_mem member)).trans periodFiner
    have clockDepth := (member_le_listMaximum depths _ (Map.mem_map_of_mem member)).trans finer
    have observed := (componentCutoff component).property grid clock periodDepth clockDepth
    have clockRead : (entry component).1.taggedReading clock = measured component :=
      congrArg List.sum (OfFn.Basic.ofFn_map_cast (word component) rfl read)
    rw [clockRead] at observed
    exact observed
  change Fraction.abs (((components.flatMap word).map read).sum -
    (((components.map charge).foldl Int.add 0 : Int) : Rational) * (4 * grid.read 1)) ≤ radius
  rw [Rat.Linear.flatMap_sum, ← cast_count_sum charge (4 * grid.read 1) components]
  exact (Rat.sum_sub_le measured expected (fun _ => share) components localPaid).trans
    ((Rat.sum_map_le_length_mul_of_bounded components (fun _ => share) share
      (fun _ _ => Basic.le_refl _)).trans (componentRadius_paid components radius positive))

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords.WordInputs
