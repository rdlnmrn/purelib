module

public import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Dependent

/-! # Positive separation of embedded nonneighboring boundary edges -/

public section

namespace Purelib.Geometry.Rational.Polygon.Boundary.Embedded

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.List.Minimum
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Fin.Product
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational.Affine

/-- Nonneighboring original edges of an embedded boundary have no closed-parameter meeting.

The original intersection law permits only the same edge or an incident
cyclic endpoint. The three retained index exclusions rule out those
contacts independently of the two unit parameters.
-/
theorem nonneighbors_disjoint {count : Nat} {positive : 0 < count}
    {coordinates : Fin count → Canonical} (embedded : Embedded positive coordinates)
    (first last : Fin count)
    (nonneighbors : first ≠ last ∧ Successor.cyclicSuccessor positive first ≠ last ∧
      Successor.cyclicSuccessor positive last ≠ first)
    (firstTime lastTime : Fraction.Rational)
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    point positive coordinates first firstTime ≠ point positive coordinates last lastTime := by
  intro same
  rcases (embedded first last firstTime lastTime firstUnit lastUnit).mp same with
    sameEdge | nextEdge | previousEdge
  · exact nonneighbors.1 sameEdge.1
  · exact nonneighbors.2.1 nextEdge.1
  · exact nonneighbors.2.2 previousEdge.1

/-- Every embedded finite boundary admits a positive common floor for its nonneighboring closed edges.

Each original nonneighboring pair supplies its exact certified segment
separation. A retained finite bank and its positive minimum give one
uniform squared-distance floor. This existence law uses only the original
embedding, including for a recursively clipped word; no numerical bound
or additional separation certificate is assumed.
-/
theorem exists_nonneighbor_bound {count : Nat} {positive : 0 < count}
    {coordinates : Fin count → Canonical} (embedded : Embedded positive coordinates) :
    ∃ allowance : Fraction.Rational, 0 < allowance ∧ NonneighborBound positive coordinates allowance := by
  let pair (index : Fin (count * count)) :=
    (Code.first positive index, Code.second positive index)
  let entry (index : Fin (count * count)) :
      {bound : Fraction.Rational // 0 < bound ∧
        ∀ (_ : (pair index).1 ≠ (pair index).2 ∧
          Successor.cyclicSuccessor positive (pair index).1 ≠ (pair index).2 ∧
            Successor.cyclicSuccessor positive (pair index).2 ≠ (pair index).1),
        ∀ (firstTime lastTime : Fraction.Rational),
          (0 ≤ firstTime ∧ firstTime ≤ 1) → (0 ≤ lastTime ∧ lastTime ≤ 1) →
          bound ≤ Norm.Basic.normSq (point positive coordinates (pair index).1 firstTime -
            point positive coordinates (pair index).2 lastTime)} := by
    let first := (pair index).1
    let last := (pair index).2
    if nonneighbors : first ≠ last ∧ Successor.cyclicSuccessor positive first ≠ last ∧
        Successor.cyclicSuccessor positive last ≠ first then
      let separated := Segment.separation (coordinates first)
        (coordinates (Successor.cyclicSuccessor positive first)) (coordinates last)
        (coordinates (Successor.cyclicSuccessor positive last)) (embedded.edge_nonzero first)
        (fun firstTime lastTime firstUnit lastUnit =>
          embedded.nonneighbors_disjoint first last nonneighbors firstTime lastTime firstUnit lastUnit)
      exact ⟨separated.val, separated.property.1, fun _ => separated.property.2⟩
    else
      exact ⟨1, by decide, fun hypotheses => (nonneighbors hypotheses).elim⟩
  let bank := DependentVector.ofFn entry
  let requests := List.ofFn fun index => (bank.get index).val
  let allowance := positiveMinimum requests
  have allowancePositive : 0 < allowance := positiveMinimum_pos requests (by
    intro value member
    obtain ⟨index, same⟩ := mem_ofFn.mp member
    exact Eq.mp (congrArg (fun value : Fraction.Rational => 0 < value) same) (bank.get index).property.1)
  refine ⟨allowance, allowancePositive, ?_⟩
  intro first last nonneighbors firstTime lastTime firstUnit lastUnit
  have firstEq := Code.first_encode positive first last
  have lastEq := Code.second_encode positive first last
  have decoded : (pair (Code.encode first last)).1 ≠ (pair (Code.encode first last)).2 ∧
      Successor.cyclicSuccessor positive (pair (Code.encode first last)).1 ≠
        (pair (Code.encode first last)).2 ∧
      Successor.cyclicSuccessor positive (pair (Code.encode first last)).2 ≠
        (pair (Code.encode first last)).1 :=
    Eq.mpr (congrArg₂ (fun first last : Fin count => first ≠ last ∧
      Successor.cyclicSuccessor positive first ≠ last ∧
        Successor.cyclicSuccessor positive last ≠ first) firstEq lastEq) nonneighbors
  have lower := (bank.get (Code.encode first last)).property.2 decoded
    firstTime lastTime firstUnit lastUnit
  have paid : allowance ≤ (bank.get (Code.encode first last)).val :=
    positiveMinimum_le_of_mem (mem_ofFn.mpr ⟨Code.encode first last, rfl⟩)
  have reading := congrArg₂ (fun first last : Fin count =>
    Norm.Basic.normSq (point positive coordinates first firstTime - point positive coordinates last lastTime))
    firstEq lastEq
  exact Eq.mp (congrArg (fun value : Fraction.Rational => allowance ≤ value) reading)
    (Fraction.Order.Basic.le_trans _ _ _ paid lower)

end Purelib.Geometry.Rational.Polygon.Boundary.Embedded
