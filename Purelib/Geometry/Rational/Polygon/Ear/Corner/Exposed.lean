module

public import Purelib.Geometry.Rational.Polygon.Ear
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Geometry.Rational.Polygon.Boundary.Separation
import Purelib.Geometry.Rational.Polygon.Boundary.Offsets
import Purelib.Geometry.Rational.Polygon.Collar
import Purelib.Geometry.Rational.Polygon.Collar.Interpolation
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Polynomial.Winding.Polygon.Coordinate.Ray.Word
import Purelib.Polynomial.Winding.Polygon.Coordinate.HalfPlane
public import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
public import Purelib.Polynomial.Dense.Gaussian.Path.Segment
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
public import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.List.Maximum.Attainment
import Purelib.Data.List.Filter
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Tactic.Ring

/-! # A positive exposed corner on the original embedded vertex word -/

public section

namespace Purelib.Geometry.Rational.Polygon.Ear.Corner

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.List.Maximum (exists_maximizer)
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Fin.Cyclic
open Purelib.Data renaming Vector → Vec
open Purelib.Geometry.Rational.Affine
open Purelib.Topology.Polygon
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Winding.Polygon

/-- A nonempty original finite coordinate family has a rightmost occurrence highest
among its real-coordinate ties.

Two attained maxima select original bounded labels. The second uses a
Boolean filter of the original labels attaining the first maximum, so
both coordinate bounds retain their original occurrence identities.
-/
private theorem exists_lexicographic_maximum {count : Nat} (positive : 0 < count)
    (coordinates : Fin count → Canonical) :
    ∃ selected : Fin count, (∀ index, (coordinates index).re ≤ (coordinates selected).re) ∧
      ∀ index, (coordinates index).re = (coordinates selected).re →
        (coordinates index).im ≤ (coordinates selected).im := by
  let indices := List.ofFn (fun index : Fin count => index)
  have member (index : Fin count) : index ∈ indices := mem_ofFn.mpr ⟨index, rfl⟩
  have nonempty : indices ≠ [] := by
    intro empty
    have impossible := member ⟨0, positive⟩
    rewrite [empty] at impossible
    cases impossible
  obtain ⟨rightmost, rightmostMember, maximalReal⟩ :=
    exists_maximizer (fun index => (coordinates index).re) indices nonempty
  let tied := indices.filter fun index =>
    decide ((coordinates index).re = (coordinates rightmost).re)
  have rightmostTied : rightmost ∈ tied :=
    Filter.mem_filter.mpr ⟨rightmostMember, decide_eq_true rfl⟩
  have tiedNonempty : tied ≠ [] := by
    intro empty
    rewrite [empty] at rightmostTied
    cases rightmostTied
  obtain ⟨selected, selectedMember, maximalImaginary⟩ :=
    exists_maximizer (fun index => (coordinates index).im) tied tiedNonempty
  have sameReal : (coordinates selected).re = (coordinates rightmost).re :=
    of_decide_eq_true (Filter.mem_filter.mp selectedMember).2
  refine ⟨selected, ?_, ?_⟩
  · intro index
    exact (maximalReal index (member index)).trans_eq sameReal.symm
  · intro index same
    have retained : index ∈ tied :=
      Filter.mem_filter.mpr ⟨member index, decide_eq_true (same.trans sameReal)⟩
    exact maximalImaginary index retained

/-- A positively oriented embedded original vertex word has an original corner of
strictly positive area.

A rightmost occurrence highest among its real-coordinate ties retains an
upward common direction: its opposite offset cannot have exterior winding
zero because the parent left-side winding is four. Its outgoing edge then
has strictly negative real displacement. The two original positive forward
projections identify the same corner's determinant as strictly positive.
This is a positive-corner statement; it asserts no triangle emptiness.
-/
theorem exists_positive {vertexCount remaining : Nat}
    (coordinates : Fin vertexCount → Canonical)
    (vertices : Vec (Fin vertexCount) (remaining + 3))
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (remaining + 2))
      (fun index => coordinates (vertices index)))
    (reference : Canonical)
    (referenceOff : ∀ (edge : Fin (remaining + 3)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (remaining + 2))
        (fun index => coordinates (vertices index)) edge time ≠ reference)
    (known : ((Stokes.VertexWord.boundary vertices).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate reference)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 4) :
    ∃ position : Fin (remaining + 3),
      0 < (ofVertices (remaining + 3) coordinates vertices position).area := by
  let positive := Nat.zero_lt_succ (remaining + 2)
  let readings := fun index : Fin (remaining + 3) => coordinates (vertices index)
  obtain ⟨selected, maximalReal, maximalImaginary⟩ :=
    exists_lexicographic_maximum positive readings
  obtain ⟨allowance, allowancePositive, separated⟩ := embedded.exists_nonneighbor_bound
  let bank := embedded.cornerDirections
  let width := Collar.widthRequest positive readings (fun index => (bank.get index).val)
    allowance
  let direction := (bank.get selected).val
  let first := readings (Predecessor.cyclicPredecessor positive selected)
  let middle := readings selected
  let last := readings (Successor.cyclicSuccessor positive selected)
  have widthPositive : 0 < width := Collar.widthRequest_positive positive readings
    (fun index => (bank.get index).val) allowancePositive
    (Boundary.directions_forward (fun index => bank.get index))
  have paired := Coordinate.vertexWordSum_positive_side_pair vertices coordinates embedded
    (fun index => bank.get index) allowance allowancePositive separated reference referenceOff known
    selected
  have rightOutside : ∀ index, (readings index).re <
      (Collar.point middle direction width).re := by
    rcases Boundary.rightmost_offset_exterior (fun index => bank.get index) selected
      maximalReal widthPositive with right | left
    · exact right
    · have zero := Coordinate.vertexWordSum_eq_zero_of_real_lt vertices coordinates _ left
      exact ((by decide : (4 : Int) ≠ 0) (paired.2.symm.trans zero)).elim
  have displacementPositive : 0 < width * direction.im := by
    have moved := Arithmetic.sub_pos_direct (rightOutside selected)
    have reading : (Collar.point middle direction width).re - middle.re =
        width * direction.im := by
      rewrite [Collar.point_read]
      ring1
    exact moved.trans_eq reading
  have imaginaryPositive : 0 < direction.im :=
    Arithmetic.pos_of_mul_pos_right_direct displacementPositive widthPositive.1
  have incomingPositive : 0 < Collar.projection first middle direction := by
    simpa only [Collar.projection, Basic.sub_re, Basic.sub_im] using
      (bank.get selected).property.1
  have outgoingPositive : 0 < Collar.projection middle last direction := by
    simpa only [Collar.projection, Basic.sub_re, Basic.sub_im] using
      (bank.get selected).property.2
  have incomingNonnegative : 0 ≤ middle.re - first.re :=
    Arithmetic.sub_nonneg_direct (maximalReal (Predecessor.cyclicPredecessor positive selected))
  have realDifferent : last.re ≠ middle.re := by
    intro same
    have imaginaryBound : last.im ≤ middle.im :=
      maximalImaginary (Successor.cyclicSuccessor positive selected) same
    have outgoingImaginaryNonpositive : last.im - middle.im ≤ 0 :=
      (Arithmetic.sub_le_sub_right_direct imaginaryBound middle.im).trans_eq (by ring1)
    have projected : Collar.projection middle last direction =
        (last.im - middle.im) * direction.im := by
      unfold Collar.projection
      rewrite [same]
      ring1
    have nonpositive := Arithmetic.mul_le_mul_of_nonneg_right_direct
      outgoingImaginaryNonpositive imaginaryPositive.1
    exact outgoingPositive.2 (projected.trans_le (nonpositive.trans_eq (by ring1)))
  have outgoingRealLess : last.re < middle.re :=
    ⟨maximalReal (Successor.cyclicSuccessor positive selected), fun reverse => realDifferent
      (Basic.le_antisymm _ _ (maximalReal (Successor.cyclicSuccessor positive selected)) reverse)⟩
  have backwardPositive : 0 < middle.re - last.re := Arithmetic.sub_pos_direct outgoingRealLess
  have weightedPositive :
      0 < (middle.re - first.re) * Collar.projection middle last direction +
        (middle.re - last.re) * Collar.projection first middle direction :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct
      (Arithmetic.mul_nonneg_direct incomingNonnegative outgoingPositive.1)
      (Arithmetic.mul_pos_direct backwardPositive incomingPositive)
  have reading : Triangle.determinant first middle last * direction.im =
      (middle.re - first.re) * Collar.projection middle last direction +
        (middle.re - last.re) * Collar.projection first middle direction :=
    (Collar.determinant_mul_im first middle last direction).trans (by ring1)
  have areaPositive : 0 < Triangle.determinant first middle last :=
    Arithmetic.positive_of_mul_pos_right_pos (weightedPositive.trans_eq reading.symm)
      imaginaryPositive
  refine ⟨selected, ?_⟩
  rewrite [ofVertices_area]
  exact areaPositive

end Purelib.Geometry.Rational.Polygon.Ear.Corner
