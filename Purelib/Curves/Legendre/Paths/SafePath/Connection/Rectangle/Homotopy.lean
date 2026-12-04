module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Context
public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Ordinary
public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Boundary.Refinement
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.AccuracyRequest.Scaling
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.LinearAlgebra.Gaussian.Norm.Successive

open Purelib.Data.Rat (AccuracyRequest)
/-! # Finite homotopies by original rectangular replacements in context -/

public section

namespace Purelib.Curves.Legendre.Paths.SafePath

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Rational.Order (weight_sum_nonnegative)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (zipWith)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian
open Connection.Rectangle

section

-- Generate the move projections with their original signed coordinate indices kept opaque.
attribute [local irreducible] Orientation.boundaryPath Orientation.start Orientation.finish

set_option genInjectivity false in
/-- Replace one of the two ordinary boundary routes in its actual unchanged context.

The rectangle's two outside certificates belong to this same box. The four
ordinary axis certificates belong to its original sides. Each of the two
whole paths retains the same leading and trailing paths in the indicated
order, and the choice records which side order occurs first.
-/
structure RectangularMove {start finish : Canonical} (first last : SafePath start finish)
    (orientation : Orientation := Orientation.increasing) where
  /-- The original parameter rectangle. -/
  box : Box
  /-- The original outside certificate at zero. -/
  zero : Box.OutsideSide.Prepared box 0
  /-- The original outside certificate at one. -/
  one : Box.OutsideSide.Prepared box 1
  /-- The retained ordinary certificates on the four actual sides. -/
  safe : BoundarySafety box orientation
  /-- The unchanged leading path. -/
  leading : SafePath start (orientation.start box)
  /-- The unchanged trailing path. -/
  trailing : SafePath (orientation.finish box) finish
  /-- Whether the first whole path traverses its horizontal side first. -/
  horizontalFirst : Bool
  /-- The first whole path uses this exact ordered subpath and context. -/
  first_eq : first = leading.append
    ((orientation.boundaryPath box horizontalFirst (safe horizontalFirst false)
      (safe horizontalFirst true)).append trailing)
  /-- The last whole path uses the other boundary and the same context. -/
  last_eq : last = leading.append
    ((orientation.boundaryPath box (!horizontalFirst) (safe (!horizontalFirst) false)
      (safe (!horizontalFirst) true)).append trailing)

constructive_injectivity RectangularMove

end

namespace RectangularMove

variable {start finish : Canonical} {first last : SafePath start finish}
    {orientation : Orientation} (move : RectangularMove first last orientation)

/-- Read the original ordinary boundary in the indicated side order. -/
@[expose] def boundary (horizontalFirst : Bool) : SafePath (orientation.start move.box) (orientation.finish move.box) :=
  orientation.boundaryPath move.box horizontalFirst (move.safe horizontalFirst false) (move.safe horizontalFirst true)

/-- Read the corresponding local preparation after the original leading path. -/
def localPreparation (horizontalFirst : Bool) (refinement : Nat) (positive : 0 < refinement)
    (initial : Vec Canonical 2) :
    (move.boundary horizontalFirst).ConnectionPreparation refinement positive
      (move.leading.prepareConnection refinement positive initial).value :=
  (move.boundary horizontalFirst).prepareConnection refinement positive
    (move.leading.prepareConnection refinement positive initial).value

/-- The original leading path's scalar amplification pays every actual arriving vector. -/
theorem arrival_norm_le (refinement : Nat) (positive : 0 < refinement) (initial : Vec Canonical 2) :
    Norm.vector (move.leading.prepareConnection refinement positive initial).value ≤
      move.leading.connectionAmplification * Norm.vector initial := by
  let prepared := move.leading.prepareConnection refinement positive initial
  exact prepared.value_norm_le.trans_eq
    (congrArg (· * Norm.vector initial) prepared.amplification_eq)

/-- The two actual suffix executions amplify the comparison of the two true local endpoints. -/
theorem difference_le (refinement : Nat) (positive : 0 < refinement) (initial : Vec Canonical 2) :
    let old := (move.localPreparation move.horizontalFirst refinement positive initial).value
    let new := (move.localPreparation (!move.horizontalFirst) refinement positive initial).value
    let continuing := move.trailing.prepareConnection refinement positive old
    Norm.vector (zipWith (· - ·) (first.prepareConnection refinement positive initial).value
      (last.prepareConnection refinement positive initial).value) ≤
      continuing.amplification * Norm.vector (zipWith (· - ·) old new) := by
  intro old new continuing
  have read := congrArg₂ (fun left right : SafePath start finish => Norm.vector (zipWith (· - ·)
    (left.prepareConnection refinement positive initial).value
    (right.prepareConnection refinement positive initial).value))
    move.first_eq move.last_eq
  exact read.trans_le (prepareConnection_context_difference_le move.leading (move.boundary move.horizontalFirst)
    (move.boundary (!move.horizontalFirst)) move.trailing refinement positive initial)

end RectangularMove

set_option genInjectivity false in
/-- An ordered finite homotopy with each adjacent change bound to its two actual paths. -/
structure RectangularHomotopy (count : Nat) {start finish : Canonical}
    (first last : SafePath start finish)
    (orientations : Fin count → Orientation := fun _ => Orientation.increasing) where
  /-- The original ordered family of paths. -/
  paths : Fin (count + 1) → SafePath start finish
  /-- The first original path. -/
  first_eq : paths 0 = first
  /-- The last original path. -/
  last_eq : paths (Fin.last count) = last
  /-- Each actual replacement between adjacent original paths. -/
  move : (index : Fin count) → RectangularMove (paths index.castSucc) (paths index.succ) (orientations index)

constructive_injectivity RectangularHomotopy

/-- Accumulate actual local rectangular comparison charges through the original ordered paths.

The provided local charges concern the independently executed two boundary
routes on the original vector arriving from each shared prefix. The whole
endpoint bound reads the original suffix amplification for each occurrence,
then telescopes the same intermediate whole-path endpoints in order.
-/
theorem RectangularHomotopy.difference_le {count : Nat} {start finish : Canonical}
    {first last : SafePath start finish} {orientations : Fin count → Orientation}
    (homotopy : RectangularHomotopy count first last orientations)
    (refinement : Nat) (positive : 0 < refinement) (initial : Vec Canonical 2) (charge : Fin count → Rational)
    (paid : ∀ index : Fin count,
      let move := homotopy.move index
      let old := (move.localPreparation move.horizontalFirst refinement positive initial).value
      let new := (move.localPreparation (!move.horizontalFirst) refinement positive initial).value
      Norm.vector (zipWith (· - ·) old new) ≤ charge index) :
    Norm.vector (zipWith (· - ·) (first.prepareConnection refinement positive initial).value
      (last.prepareConnection refinement positive initial).value) ≤
      (count : Rational) * sumFin (fun index =>
        let move := homotopy.move index
        let old := (move.localPreparation move.horizontalFirst refinement positive initial).value
        (move.trailing.prepareConnection refinement positive old).amplification * charge index) := by
  let endpoints := fun index => (homotopy.paths index).prepareConnection refinement positive initial |>.value
  let propagated := fun index =>
    let move := homotopy.move index
    let old := (move.localPreparation move.horizontalFirst refinement positive initial).value
    (move.trailing.prepareConnection refinement positive old).amplification * charge index
  have estimated := Norm.vector_successive_le endpoints propagated (fun index => by
    let move := homotopy.move index
    let old := (move.localPreparation move.horizontalFirst refinement positive initial).value
    let tail := move.trailing.prepareConnection refinement positive old
    exact (move.difference_le refinement positive initial).trans
      (mul_le_mul_of_nonneg_left_direct (paid index) tail.amplification_nonnegative))
  have read := congrArg₂ (fun left right : SafePath start finish => Norm.vector (zipWith (· - ·)
    (left.prepareConnection refinement positive initial).value
    (right.prepareConnection refinement positive initial).value))
    homotopy.first_eq homotopy.last_eq
  exact read.symm.trans_le estimated

namespace RectangularHomotopy

variable {count : Nat} {start finish : Canonical} {first last : SafePath start finish}
    {orientations : Fin count → Orientation} (homotopy : RectangularHomotopy count first last orientations)

/-- Regard one actual contextual replacement as an ordered single-move homotopy. -/
def single {orientation : Orientation} (move : RectangularMove first last orientation) :
    RectangularHomotopy 1 first last (fun _ => orientation) :=
  ⟨Fin.cases first (fun _ => last), rfl, rfl, fun index => by
    have only : index = 0 := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ index.isLt) (Nat.zero_le _))
    cases only
    exact move⟩

/-- Sum the pure suffix amplifications scaled by the number of ordered moves. -/
private def suffixCharge : Rational :=
  (count : Rational) * sumFin (fun index => (homotopy.move index).trailing.connectionAmplification)

/-- The ordered finite suffix sum scales a nonnegative local charge. -/
private theorem suffixCharge_nonnegative : 0 ≤ homotopy.suffixCharge :=
  mul_nonneg_direct (Cast.Order.natCast_le_direct (Nat.zero_le count))
    (weight_sum_nonnegative _ (fun index => (homotopy.move index).trailing.connectionAmplification_nonnegative))

/-- A unit of margin makes the original suffix charge strictly positive. -/
private theorem suffixCharge_divisor_positive : 0 < homotopy.suffixCharge + 1 :=
  (show 0 = homotopy.suffixCharge + -homotopy.suffixCharge by ring1).trans_lt
    (add_lt_add_left_direct
      ((neg_le_neg_direct homotopy.suffixCharge_nonnegative).trans_lt (by decide +kernel)) _)

/-- Allocate one strict local request that pays the whole ordered suffix-amplified comparison.

The divisor is one plus the total suffix charge. The added unit preserves a
positive local request and strict final clearance even for an empty chain.
-/
def localRequest (request : AccuracyRequest) : AccuracyRequest :=
  request.divide (homotopy.suffixCharge + 1) homotopy.suffixCharge_divisor_positive

/-- Paying the local requests on the actual arriving vectors pays the two whole original paths. -/
theorem difference_lt_of_local (request : AccuracyRequest) (refinement : Nat) (positive : 0 < refinement)
    (initial : Vec Canonical 2)
    (paid : ∀ index : Fin count,
      let move := homotopy.move index
      Norm.vector (zipWith (· - ·)
        (move.localPreparation move.horizontalFirst refinement positive initial).value
        (move.localPreparation (!move.horizontalFirst) refinement positive initial).value) ≤
        (homotopy.localRequest request).tolerance) :
    Norm.vector (zipWith (· - ·) (first.prepareConnection refinement positive initial).value
      (last.prepareConnection refinement positive initial).value) < request.tolerance := by
  let localTolerance := (homotopy.localRequest request).tolerance
  let gain := fun index : Fin count => (homotopy.move index).trailing.connectionAmplification
  have telescoped := homotopy.difference_le refinement positive initial (fun _ => localTolerance) paid
  have read : _ = homotopy.suffixCharge * localTolerance := calc
    _ = (count : Rational) * sumFin (fun index => gain index * localTolerance) := by
      apply congrArg ((count : Rational) * ·)
      apply sumFin_congr
      intro index
      let move := homotopy.move index
      let old := (move.localPreparation move.horizontalFirst refinement positive initial).value
      exact congrArg (· * localTolerance)
        (move.trailing.prepareConnection refinement positive old).amplification_eq
    _ = homotopy.suffixCharge * localTolerance := by
      rw [sumFin_mul_right]
      unfold suffixCharge gain
      ring1
  have margin : homotopy.suffixCharge * localTolerance <
      (homotopy.suffixCharge + 1) * localTolerance := by
    apply mul_lt_mul_of_pos_right_direct _ (homotopy.localRequest request).positive
    exact (show homotopy.suffixCharge = homotopy.suffixCharge + 0 by ring1).trans_lt
      (add_lt_add_left_direct (show (0 : Rational) < 1 by decide +kernel) _)
  have cancelled : (homotopy.suffixCharge + 1) * localTolerance = request.tolerance := by
    change (homotopy.suffixCharge + 1) *
      (request.divide _ homotopy.suffixCharge_divisor_positive).tolerance = _
    rw [request.divide_tolerance]
    calc
      _ = (request.tolerance / (homotopy.suffixCharge + 1)) * (homotopy.suffixCharge + 1) := by ring1
      _ = request.tolerance := Field.div_mul_cancel_of_ne _ _ homotopy.suffixCharge_divisor_positive.ne'
  exact (telescoped.trans_eq read).trans_lt (margin.trans_eq cancelled)

end RectangularHomotopy

end Purelib.Curves.Legendre.Paths.SafePath

end
