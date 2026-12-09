module

public import Purelib.LinearAlgebra.Coordinates3.Matrix
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Data.Rat.Interval.Arithmetic.Square
import Purelib.Tactic.Ring

/-! Entrywise rational interval enclosures and operations for three-coordinate vectors and matrices. -/

namespace Purelib.LinearAlgebra.Coordinates3

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Arithmetic (add add_contains sub sub_contains mul mul_contains)

/-- Each actual vector coordinate belongs to its corresponding retained interval. -/
public abbrev ContainsVector (ranges : Vector Bounds) (value : Vector Rational) : Prop :=
  ranges.t.Contains value.t ∧ ranges.r.Contains value.r ∧ ranges.s.Contains value.s

/-- Each actual matrix entry belongs to its corresponding retained interval. -/
public abbrev ContainsMatrix (ranges : Matrix3 Bounds) (value : Matrix3 Rational) : Prop :=
  ranges.tt.Contains value.tt ∧ ranges.tr.Contains value.tr ∧ ranges.ts.Contains value.ts ∧
    ranges.rt.Contains value.rt ∧ ranges.rr.Contains value.rr ∧ ranges.rs.Contains value.rs ∧
    ranges.st.Contains value.st ∧ ranges.sr.Contains value.sr ∧ ranges.ss.Contains value.ss

namespace Enclosure

/-- Enclose the direct signed two-by-two minor of two coefficient pairs. -/
public def minor (a b c d : Bounds) : Bounds := sub (mul a b) (mul c d)

/-- Each enclosed two-by-two minor carries the exact product signs. -/
public theorem minor_contains {a b c d : Bounds} {x y z w : Rational}
    (ha : a.Contains x) (hb : b.Contains y) (hc : c.Contains z) (hd : d.Contains w) :
    (minor a b c d).Contains (x * y - z * w) :=
  sub_contains (mul_contains a b ha hb) (mul_contains c d hc hd)

/-- Enclose the determinant by the original signed Laplace combination of the matrix intervals. -/
public def determinant (m : Matrix3 Bounds) : Bounds :=
  add (sub (mul m.tt (minor m.rr m.ss m.rs m.sr)) (mul m.tr (minor m.rt m.ss m.rs m.st)))
    (mul m.ts (minor m.rt m.sr m.rr m.st))

/-- The interval determinant contains the determinant of every admitted exact matrix. -/
public theorem determinant_contains {ranges : Matrix3 Bounds} {value : Matrix3 Rational}
    (inside : ContainsMatrix ranges value) : (determinant ranges).Contains value.determinant := by
  obtain ⟨tt, tr, ts, rt, rr, rs, st, sr, ss⟩ := inside
  exact add_contains _ _ (sub_contains (mul_contains _ _ tt (minor_contains rr ss rs sr))
    (mul_contains _ _ tr (minor_contains rt ss rs st))) (mul_contains _ _ ts (minor_contains rt sr rr st))

/-- Enclose the exact nine signed minors of the original ambient adjugate. -/
public def adjugate (ranges : Matrix3 Bounds) : Matrix3 Bounds :=
  ⟨minor ranges.rr ranges.ss ranges.rs ranges.sr, minor ranges.ts ranges.sr ranges.tr ranges.ss,
    minor ranges.tr ranges.rs ranges.ts ranges.rr, minor ranges.rs ranges.st ranges.rt ranges.ss,
    minor ranges.tt ranges.ss ranges.ts ranges.st, minor ranges.ts ranges.rt ranges.tt ranges.rs,
    minor ranges.rt ranges.sr ranges.rr ranges.st, minor ranges.tr ranges.st ranges.tt ranges.sr,
    minor ranges.tt ranges.rr ranges.tr ranges.rt⟩

/-- The matrix enclosure's adjugate contains the exact original adjugate. -/
public theorem adjugate_contains {ranges : Matrix3 Bounds} {value : Matrix3 Rational}
    (inside : ContainsMatrix ranges value) : ContainsMatrix (adjugate ranges) value.adjugate := by
  obtain ⟨tt, tr, ts, rt, rr, rs, st, sr, ss⟩ := inside
  exact ⟨minor_contains rr ss rs sr, minor_contains ts sr tr ss, minor_contains tr rs ts rr,
    minor_contains rs st rt ss, minor_contains tt ss ts st, minor_contains ts rt tt rs,
    minor_contains rt sr rr st, minor_contains tr st tt sr, minor_contains tt rr tr rt⟩

/-- Enclose the original signed three-coordinate dot product. -/
public def dot (left right : Vector Bounds) : Bounds :=
  add (add (mul left.t right.t) (mul left.r right.r)) (mul left.s right.s)

/-- The interval dot product contains the original signed dot product. -/
public theorem dot_contains {left right : Vector Bounds} {first last : Vector Rational}
    (hfirst : ContainsVector left first) (hlast : ContainsVector right last) :
    (dot left right).Contains (first.dot last) :=
  add_contains _ _ (add_contains _ _ (mul_contains _ _ hfirst.1 hlast.1)
    (mul_contains _ _ hfirst.2.1 hlast.2.1)) (mul_contains _ _ hfirst.2.2 hlast.2.2)

/-- The right action of an interval matrix on an interval vector uses its three column pairings. -/
public def rowMul (vector : Vector Bounds) (matrix : Matrix3 Bounds) : Vector Bounds :=
  ⟨dot vector ⟨matrix.tt, matrix.rt, matrix.st⟩, dot vector ⟨matrix.tr, matrix.rr, matrix.sr⟩,
    dot vector ⟨matrix.ts, matrix.rs, matrix.ss⟩⟩

/-- Each component of the original row action lies in its computed column pairing interval. -/
public theorem rowMul_contains {vector : Vector Bounds} {matrix : Matrix3 Bounds}
    {first : Vector Rational} {second : Matrix3 Rational}
    (hfirst : ContainsVector vector first) (hsecond : ContainsMatrix matrix second) :
    ContainsVector (rowMul vector matrix) (second.rowMul first) := by
  obtain ⟨tt, tr, ts, rt, rr, rs, st, sr, ss⟩ := hsecond
  exact ⟨dot_contains (right := ⟨matrix.tt, matrix.rt, matrix.st⟩)
      (last := ⟨second.tt, second.rt, second.st⟩) hfirst ⟨tt, rt, st⟩,
    dot_contains (right := ⟨matrix.tr, matrix.rr, matrix.sr⟩)
      (last := ⟨second.tr, second.rr, second.sr⟩) hfirst ⟨tr, rr, sr⟩,
    dot_contains (right := ⟨matrix.ts, matrix.rs, matrix.ss⟩)
      (last := ⟨second.ts, second.rs, second.ss⟩) hfirst ⟨ts, rs, ss⟩⟩

/-- Enclose the original three-coordinate vector quadrance. -/
public def quadrance (range : Vector Bounds) : Bounds :=
  add (add range.t.square range.r.square) range.s.square

/-- The squared coordinate intervals contain the original vector quadrance. -/
public theorem quadrance_contains {range : Vector Bounds} {value : Vector Rational}
    (inside : ContainsVector range value) : (quadrance range).Contains value.quadrance := by
  have result := add_contains _ _ (add_contains _ _ (Bounds.square_contains inside.1)
    (Bounds.square_contains inside.2.1)) (Bounds.square_contains inside.2.2)
  refine ⟨result.1.trans_eq ?_, ?_⟩
  · dsimp only [Vector.quadrance, Vector.dot]; ring1
  · exact (show value.quadrance = value.t ^ 2 + value.r ^ 2 + value.s ^ 2 by
      dsimp only [Vector.quadrance, Vector.dot]; ring1).trans_le result.2

end Enclosure

end Purelib.LinearAlgebra.Coordinates3
