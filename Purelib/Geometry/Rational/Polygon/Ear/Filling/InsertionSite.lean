module

public import Purelib.Geometry.Rational.Polygon.Ear.Filling.Location
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.Membership
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Polygon.Stokes.Occurrences

/-! # Original face and internal diagonal sites in positive ear fillings -/

namespace Purelib.Geometry.Rational.Polygon.Ear.Filling.Certificate

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List
open Purelib.Geometry.Rational.Affine
open Purelib.Topology.Polygon.Stokes

variable {coordinates : Fin vertexCount → Canonical}
  {vertices : Vec (Fin vertexCount) (remaining + 3)}

/-- An inserted point keeps a strict face location or a strict clock on an original internal diagonal.

The saved location supplies the parent face and exact point. The diagonal
alternative retains its native directed side and membership in the same
original paired edge list.
-/
@[expose] public def InsertionSite (filled : Certificate coordinates vertices) (query : Canonical)
    (located : filled.Location query) :=
  let pair := located.2.val
  PSum (0 < pair.1 ∧ pair.1 < 1 ∧ 0 < pair.2 ∧ pair.2 < 1)
    ((side : Fin 3) × {time : Rational //
      let edge := (filled.val.faces located.1).edge side
      0 < time ∧ time < 1 ∧ line (coordinates edge.start) (coordinates edge.finish - coordinates edge.start) time =
        query ∧ edge ∈ pairedEdgeOccurrences filled.val.internalEdges ∧ edge ∉ filled.val.boundary})

/-- The first source vertex is read at outer parameter zero. -/
private theorem point_zero (first second third : Canonical) (inner : Rational) :
    Triangle.point first second third 0 inner = first := line_zero _ _

/-- Inner parameter zero gives the original first-to-second directed side. -/
private theorem point_first (first second third : Canonical) (outer : Rational) :
    Triangle.point first second third outer 0 = line first (second - first) outer :=
  congrArg (fun endpoint => line first (endpoint - first) outer) (line_zero second (third - second))

/-- Prepare an insertion at the supplied exact location away from old vertices and the original boundary.

The four endpoint tests use the retained affine clocks. If a side has
zero opposite weight, its calculated directed clock is strict, and
exclusion from the original boundary places it in the actual internal
pair bank. All other readings give a strict face insertion.
-/
public def prepareInsertionSite (filled : Certificate coordinates vertices) (query : Canonical)
    (located : filled.Location query)
    (outside : ∀ edge ∈ filled.val.boundary, ∀ time : Rational, (0 ≤ time ∧ time ≤ 1) →
      line (coordinates edge.start) (coordinates edge.finish - coordinates edge.start) time ≠ query)
    (avoid : let face := filled.val.faces located.1
      query ≠ coordinates face.first ∧ query ≠ coordinates face.second ∧ query ≠ coordinates face.third) :
    filled.InsertionSite query located := by
  let face := filled.val.faces located.1
  let first := coordinates face.first
  let second := coordinates face.second
  let third := coordinates face.third
  let outer := located.2.val.1
  let inner := located.2.val.2
  have point : Triangle.point first second third outer inner = query := located.2.property.2.2
  have outerUnit := located.2.property.1
  have innerUnit := located.2.property.2.1
  have onSide (side : Fin 3) (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1)
      (read : line (coordinates (face.edge side).start)
        (coordinates (face.edge side).finish - coordinates (face.edge side).start) time = query)
      (start : query ≠ coordinates (face.edge side).start)
      (finish : query ≠ coordinates (face.edge side).finish) : filled.InsertionSite query located := by
    let edge := face.edge side
    let span := line (coordinates edge.start) (coordinates edge.finish - coordinates edge.start)
    have nonzero : time ≠ 0 := fun equal => start
      (read.symm.trans ((congrArg span equal).trans (line_zero _ _)))
    have nonunit : time ≠ 1 := fun equal => finish
      (read.symm.trans ((congrArg span equal).trans (line_one _ _)))
    have occurs := (triangleEdgeOccurrences_mem_iff filled.val.faces edge).mpr ⟨located.1, side, rfl⟩
    have incident := (EdgeReordering.mem_iff filled.val.incidence edge).mp occurs
    have absent : edge ∉ filled.val.boundary := fun member => outside edge member time unit read
    have paired : edge ∈ pairedEdgeOccurrences filled.val.internalEdges :=
      (Membership.mem_append.mp incident).resolve_left absent
    exact .inr ⟨side, time, lt_of_le_of_ne unit.1 (Ne.symm nonzero), lt_of_le_of_ne unit.2 nonunit,
      read, paired, absent⟩
  if start : outer = 0 then
    exact (avoid.1 (point.symm.trans ((congrArg (fun time => Triangle.point first second third time inner)
      start).trans (point_zero first second third inner)))).elim
  else if across : outer = 1 then
    have read := (Triangle.point_one first second third inner).symm.trans
      ((congrArg (fun time => Triangle.point first second third time inner) across).symm.trans point)
    exact onSide 1 inner innerUnit read avoid.2.1 avoid.2.2
  else if bottom : inner = 0 then
    have read := (point_first first second third outer).symm.trans
      ((congrArg (Triangle.point first second third outer) bottom).symm.trans point)
    exact onSide 0 outer outerUnit read avoid.1 avoid.2.1
  else if closing : inner = 1 then
    have unit : 0 ≤ 1 - outer ∧ 1 - outer ≤ 1 :=
      ⟨Arithmetic.sub_nonneg_direct outerUnit.2,
        (Arithmetic.sub_le_sub_left_direct outerUnit.1 1).trans_eq (by decide)⟩
    have forward := (Triangle.point_last first second third outer).symm.trans
      ((congrArg (Triangle.point first second third outer) closing).symm.trans point)
    have read := (Segment.line_reverse first third outer).trans forward
    exact onSide 2 (1 - outer) unit read avoid.2.2 avoid.1
  else
    exact .inl ⟨lt_of_le_of_ne outerUnit.1 (Ne.symm start), lt_of_le_of_ne outerUnit.2 across,
      lt_of_le_of_ne innerUnit.1 (Ne.symm bottom), lt_of_le_of_ne innerUnit.2 closing⟩

end Purelib.Geometry.Rational.Polygon.Ear.Filling.Certificate
