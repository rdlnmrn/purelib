module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Quadrature
public import Purelib.Geometry.Plane.RationalForm
public import Purelib.Integration.Partition.Interval.Reading.Reversal
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Quadrature.Refinement
import Purelib.Data.List.Rat.Linear
import Purelib.Tactic.Ring

/-! # Signed boundary readings of the retained stellar parameter triangles -/

open Purelib.Data.Rat
open Fraction (Rational)

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Geometry.Plane
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Integration.Partition renaming Interval → AxisCell
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Evaluate a prescribed original one-form on the actual straight parameter edge and its oriented velocity. -/
@[expose] public def edgeCoefficient (triangle : Triangle) (forms : VectorData (RationalFunction 2) 2)
    (edge : Fin 3) (time : Rational) : Rational :=
  RationalForm.value forms (triangle.edge edge time) (triangle.edgeVelocity edge)

/-- The child trace of the retained exterior edge reads exactly the parent's original trace. -/
public theorem child_edgeCoefficient (triangle : Triangle)
    (center : InteriorPoint triangle.first triangle.second triangle.third)
    (forms : VectorData (RationalFunction 2) 2) (edge : Fin 3) (time : Rational) :
    (triangle.child center edge).edgeCoefficient forms 0 time = triangle.edgeCoefficient forms edge time := rfl

/-- The actual shared radial side has opposite coefficients at its paired clocks, for every original form. -/
public theorem child_radialCoefficient (triangle : Triangle)
    (center : InteriorPoint triangle.first triangle.second triangle.third)
    (forms : VectorData (RationalFunction 2) 2) (edge : Fin 3) (time : Rational) :
    (triangle.child center edge).edgeCoefficient forms 1 time =
      -(triangle.child center (Corner.nextPosition edge)).edgeCoefficient forms 2 (1 - time) := by
  unfold edgeCoefficient
  rw [triangle.child_radial]
  dsimp only [RationalForm.value]
  change
    (center.point.x - (triangle.vertex (Corner.nextPosition edge)).x) * _ +
        (center.point.y - (triangle.vertex (Corner.nextPosition edge)).y) * _ =
      -(((triangle.vertex (Corner.nextPosition edge)).x - center.point.x) * _ +
        ((triangle.vertex (Corner.nextPosition edge)).y - center.point.y) * _)
  ring1

/-- Use the arithmetic mean of the forward and reflected tag sums on the same uniform unit partition.

The two actual readings give equal weight to the two endpoints of every
dyadic interval. Reversing an oriented trace therefore reverses this
reading exactly, even at coarse depth.
-/
public def edgeReading (clock : List AxisCell) (coefficient : Rational → Rational) : Rational :=
  (AxisCell.taggedReading clock coefficient +
    AxisCell.taggedReading clock (fun time => coefficient (1 - time))) / 2

/-- The symmetric reading of a zero coefficient is exactly zero. -/
public theorem edgeReading_zero (clock : List AxisCell) : edgeReading clock (fun _ => 0) = 0 := by
  have zeros : AxisCell.taggedReading clock (fun _ => 0) = 0 := by
    unfold AxisCell.taggedReading
    exact (Purelib.Data.List.Rat.Linear.sum_congr _ _ clock
      (fun _ _ => Fraction.Field.mul_zero_direct _)).trans
      (Purelib.Data.List.Rat.Linear.sum_zero clock)
  unfold edgeReading
  rw [zeros]
  decide +kernel

/-- The symmetric dyadic reading equals its left-tag reading plus the exact endpoint correction. -/
public theorem edgeReading_eq_tagged_add (span : Bounds) (depth : Nat) (read : Rational → Rational)
    (midpoint : span.lower + span.upper = 1) :
    edgeReading (AxisCell.dyadic span depth) read =
      AxisCell.taggedReading (AxisCell.dyadic span depth) read +
        (span.width * (1 / 2 : Rational) ^ depth) * (read span.upper - read span.lower) / 2 := by
  let clock := AxisCell.dyadic span depth
  let first := AxisCell.taggedReading clock read
  let reflected := AxisCell.taggedReading clock (fun time => read (1 - time))
  have correction := AxisCell.taggedReading_reflect_sub_eq span depth read
  rw [midpoint] at correction
  rw [← correction]
  unfold edgeReading
  change (first + reflected) / 2 = first + (reflected - first) / 2
  have nonzero : (2 : Rational) ≠ 0 := by decide +kernel
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero,
    show (first + (reflected - first) / 2) * 2 =
      first * 2 + (reflected - first) / 2 * 2 by ring1,
    Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
  ring1

/-- Equal coefficients at every time give equal readings of the retained clock. -/
public theorem edgeReading_congr (clock : List AxisCell) {first last : Rational → Rational}
    (same : ∀ time, first time = last time) : edgeReading clock first = edgeReading clock last := by
  unfold edgeReading
  rw [AxisCell.taggedReading_congr clock (fun cell _ => same cell.start),
    AxisCell.taggedReading_congr clock (first := fun time => first (1 - time))
      (last := fun time => last (1 - time)) (fun cell _ => same (1 - cell.start))]

/-- The symmetric edge reading cancels an actual opposite orientation without a quadrature tolerance. -/
public theorem edgeReading_reverse (clock : List AxisCell) {first last : Rational → Rational}
    (paired : ∀ time, first time = -last (1 - time)) :
    edgeReading clock first = -edgeReading clock last := by
  have zeros : AxisCell.taggedReading clock (fun _ => 0) = 0 := by
    unfold AxisCell.taggedReading
    exact (Purelib.Data.List.Rat.Linear.sum_congr _ _ clock
      (fun _ _ => Fraction.Field.mul_zero_direct _)).trans
      (Purelib.Data.List.Rat.Linear.sum_zero clock)
  have negative (coefficient : Rational → Rational) :
      AxisCell.taggedReading clock (fun time => -coefficient time) = -AxisCell.taggedReading clock coefficient := by
    have same : AxisCell.taggedReading clock (fun time => -coefficient time) =
        AxisCell.taggedReading clock (fun time => (-1 : Rational) * coefficient time + 0) :=
      AxisCell.taggedReading_congr clock fun cell _ => by ring1
    rw [same, AxisCell.taggedReading_linear, zeros]
    ring1
  have firstReverse : AxisCell.taggedReading clock first =
      AxisCell.taggedReading clock (fun time => -last (1 - time)) :=
    AxisCell.taggedReading_congr clock fun cell _ => paired cell.start
  have lastReverse : AxisCell.taggedReading clock (fun time => first (1 - time)) =
      AxisCell.taggedReading clock (fun time => -last time) :=
    AxisCell.taggedReading_congr clock fun cell _ => by
      rw [paired, show (1 : Rational) - (1 - cell.start) = cell.start by ring1]
  unfold edgeReading
  rw [firstReverse, lastReverse]
  have reflected := negative (fun time => last (1 - time))
  rw [reflected, negative last]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Sum the three actual oriented edge readings using one shared clock. -/
public def boundaryReading (triangle : Triangle) (forms : VectorData (RationalFunction 2) 2)
    (clock : List AxisCell) : Rational :=
  edgeReading clock (triangle.edgeCoefficient forms 0) +
    edgeReading clock (triangle.edgeCoefficient forms 1) +
    edgeReading clock (triangle.edgeCoefficient forms 2)

/-- Read the three original finite contributions separately. -/
public theorem boundaryReading_eq (triangle : Triangle) (forms : VectorData (RationalFunction 2) 2)
    (clock : List AxisCell) :
    triangle.boundaryReading forms clock =
      edgeReading clock (triangle.edgeCoefficient forms 0) +
        edgeReading clock (triangle.edgeCoefficient forms 1) +
        edgeReading clock (triangle.edgeCoefficient forms 2) := by
  unfold boundaryReading
  rfl

/-- The three child boundary readings sum exactly to the original triangle boundary reading.

Every retained exterior edge has its original parameter. Each newly
paired spoke is read twice with opposite orientation and therefore has
zero net contribution on the shared clock.
-/
public theorem boundaryReading_children (triangle : Triangle)
    (center : InteriorPoint triangle.first triangle.second triangle.third)
    (forms : VectorData (RationalFunction 2) 2) (clock : List AxisCell) :
    (triangle.child center 0).boundaryReading forms clock +
      (triangle.child center 1).boundaryReading forms clock +
      (triangle.child center 2).boundaryReading forms clock =
      triangle.boundaryReading forms clock := by
  have outer (edge : Fin 3) :
      edgeReading clock ((triangle.child center edge).edgeCoefficient forms 0) =
        edgeReading clock (triangle.edgeCoefficient forms edge) :=
    edgeReading_congr clock (triangle.child_edgeCoefficient center forms edge)
  have inner (edge : Fin 3) :
      edgeReading clock ((triangle.child center edge).edgeCoefficient forms 1) =
        -edgeReading clock ((triangle.child center (Corner.nextPosition edge)).edgeCoefficient forms 2) :=
    edgeReading_reverse clock (triangle.child_radialCoefficient center forms edge)
  unfold boundaryReading
  rw [outer 0, outer 1, outer 2, inner 0, inner 1, inner 2]
  change
    (edgeReading clock (triangle.edgeCoefficient forms 0) -
        edgeReading clock ((triangle.child center 1).edgeCoefficient forms 2) +
        edgeReading clock ((triangle.child center 0).edgeCoefficient forms 2)) +
      (edgeReading clock (triangle.edgeCoefficient forms 1) -
        edgeReading clock ((triangle.child center 2).edgeCoefficient forms 2) +
        edgeReading clock ((triangle.child center 1).edgeCoefficient forms 2)) +
      (edgeReading clock (triangle.edgeCoefficient forms 2) -
        edgeReading clock ((triangle.child center 0).edgeCoefficient forms 2) +
        edgeReading clock ((triangle.child center 2).edgeCoefficient forms 2)) = _
  ring1

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh

open Purelib.Data renaming Vector → VectorData
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Integration.Partition renaming Interval → AxisCell
open Purelib.RationalFunctions.Multivariate (RationalFunction)

universe u v

variable {rootVertices rootFaces vertices lastFaces : Nat}
  {Ambient : Type u} {Observation : Fin rootFaces → Type v}
  {original : Stokes.Triangulation rootVertices rootFaces} {charts : Charts rootFaces Ambient Observation}

/-- Sum the finite boundary readings with the original one-form for each source chart. -/
public def boundaryReading (mesh : Mesh original charts vertices lastFaces)
    (forms : Fin rootFaces → VectorData (RationalFunction 2) 2) (clock : List AxisCell) : Rational :=
  sumFin fun cell => (mesh.triangles cell).boundaryReading (forms (mesh.source cell)) clock

/-- Read the actual finite chartwise sum on its original cell indices. -/
public theorem boundaryReading_eq (mesh : Mesh original charts vertices lastFaces)
    (forms : Fin rootFaces → VectorData (RationalFunction 2) 2) (clock : List AxisCell) :
    mesh.boundaryReading forms clock =
      sumFin (fun cell => (mesh.triangles cell).boundaryReading (forms (mesh.source cell)) clock) := by
  unfold boundaryReading
  rfl

/-- A stellar insertion preserves the total signed boundary reading on the original chart forms.

Every untouched face reads the same original bank. The inserted triangle
preserves its retained exterior, with each new spoke paired entirely
inside the same original chart.
-/
public theorem insert_boundaryReading {oldFaces : Nat}
    (mesh : Mesh original charts vertices (oldFaces + 1)) (selected : Fin (oldFaces + 1))
    (center : InteriorPoint (mesh.triangles selected).first (mesh.triangles selected).second
      (mesh.triangles selected).third)
    (forms : Fin rootFaces → VectorData (RationalFunction 2) 2) (clock : List AxisCell) :
    (mesh.insert selected center).boundaryReading forms clock = mesh.boundaryReading forms clock := by
  let inserted := mesh.insert selected center
  let first (cell : Fin (oldFaces + 1)) :=
    (mesh.triangles cell).boundaryReading (forms (mesh.source cell)) clock
  let last (cell : Fin (oldFaces + 3)) :=
    (inserted.triangles cell).boundaryReading (forms (inserted.source cell)) clock
  have changeReading := insert_sum_sub selected first last (fun cell different => by
    have retained := mesh.insert_oldFace selected center cell different
    change last (Insertion.oldFace selected cell) = first cell
    unfold first last inserted
    rw [retained.1, retained.2])
  have readChild (cell : Fin 3) :
      last (Insertion.childFace cell) =
        ((mesh.triangles selected).child center cell).boundaryReading (forms (mesh.source selected)) clock := by
    have retained := mesh.insert_child selected center cell
    unfold last inserted
    rw [retained.1, retained.2]
  rw [readChild 0, readChild 1, readChild 2, Triangle.boundaryReading_children] at changeReading
  change sumFin last = sumFin first
  have zero : sumFin last - sumFin first = 0 :=
    changeReading.trans (show first selected - first selected = 0 by ring1)
  calc
    _ = (sumFin last - sumFin first) + sumFin first := by ring1
    _ = _ := by rw [zero, Fraction.Field.zero_add]

/-- Every compatible centroid depth has exactly the original total boundary reading. -/
public theorem atDepth_boundaryReading {oldFaces : Nat}
    (mesh : Mesh original charts vertices (oldFaces + 1)) (depth : Nat)
    (forms : Fin rootFaces → VectorData (RationalFunction 2) 2) (clock : List AxisCell) :
    (mesh.atDepth depth).boundaryReading forms clock = mesh.boundaryReading forms clock := by
  induction depth with
  | zero => rw [mesh.atDepth_zero]
  | succ depth previous =>
    rw [mesh.atDepth_succ, insert_boundaryReading]
    exact previous

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh
