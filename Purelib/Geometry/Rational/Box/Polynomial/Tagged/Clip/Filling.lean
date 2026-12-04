module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

/-! # Retained interior graph charts for the original clipping leaves -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ClipCell

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source : Canonical → Rational}
variable (cell : ClipCell model source)

set_option genInjectivity false in
/-- The original strictly retained box, including the sign and geometric width certificates. -/
public structure Kept where
  /-- The entire original retained interval lies inside the weak clipping inequality. -/
  negative : cell.range.upper < 0
  /-- The original classification retained this leaf strictly inside. -/
  original : cell.side = .inside negative
  /-- Both physical widths of the original kept box are positive. -/
  proper : cell.sample.box.Proper

namespace Kept

/-- The same original box gives its canonical graph strip without a change of physical coordinates. -/
public def strip (_kept : Kept cell) : GraphStrip := GraphStrip.ofBox cell.sample.box

/-- The original interval oracle proves the true ambient inequality everywhere in the kept box. -/
public theorem negativeAt (kept : Kept cell) {tag : Canonical} (inside : cell.sample.box.Contains tag) :
    clipValue model tag < 0 :=
  (cell.contains_value inside).2.trans_lt kept.negative

/-- The strip of a kept original box is regular in the physical graph coordinates. -/
public theorem regular (kept : Kept cell) : (kept.strip cell).Regular :=
  GraphStrip.ofBox_regular cell.sample.box kept.proper.2

/-- The exact physical strip reads the entire original kept leaf. -/
public theorem contains_iff (kept : Kept cell) (point : Point Rational) :
    (kept.strip cell).Contains point ↔ cell.sample.box.Contains ⟨point.x, point.y⟩ :=
  GraphStrip.ofBox_contains cell.sample.box point

/-- Existing graph slabs retain the original strictly positive width of the kept box. -/
public def slabs (kept : Kept cell) (cuts : List Rational) : GraphStrip.Slabs (kept.strip cell) cuts :=
  GraphStrip.Slabs.ofCuts (kept.strip cell) cuts kept.proper.1

/-- The original kept chart carries the same retained signed observation as its source leaf. -/
public theorem interior_eq (kept : Kept cell) : cell.interior = cell.sample.weighted := by
  unfold ClipCell.interior
  rw [kept.original]

end Kept

set_option genInjectivity false in
/-- Retain the original leaf classification, together with the geometric check for a kept box. -/
public inductive Filling
  | kept (saved : Kept cell)
  | degenerate (negative : cell.range.upper < 0) (original : cell.side = .inside negative)
      (failed : ¬ cell.sample.box.Proper)
  | outside (positive : 0 < cell.range.lower) (original : cell.side = .outside positive)
  | contact (possible : cell.range.Contains 0) (original : cell.side = .contact possible)

/-- Inspect a leaf once without dropping any unresolved contact or degenerate original kept occurrence. -/
public def checkFilling : Filling cell :=
  match checked : cell.side with
  | .inside negative =>
    if proper : cell.sample.box.xLower < cell.sample.box.xUpper ∧
        cell.sample.box.yLower < cell.sample.box.yUpper then .kept ⟨negative, checked, proper⟩
    else .degenerate negative checked proper
  | .outside positive => .outside positive checked
  | .contact possible => .contact possible checked

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ClipCell
