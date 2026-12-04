module

import Purelib.Geometry.Surfaces.Implicit.Centered
meta import Purelib.Geometry.Surfaces.Implicit.Centered
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field

/-! # Centered regularity at the original computed subdivision depth -/

namespace TestPurelib.Geometry.ImplicitCenteredRegularity

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Implicit
open Purelib.Polynomial.Multivariate (Sparse)

/-- Compare the depth-zero and sufficient-depth scans for one original coordinate polynomial. -/
private def resolves : Bool :=
  let interval : Bounds := ⟨-(1 / 8), 1 / 8, by decide +kernel⟩
  let zero : Bounds := ⟨0, 0, by decide +kernel⟩
  let box : Box := ⟨fun direction => if direction = 2 then interval else zero⟩
  let equation : Sparse Rational 3 := Sparse.atom 2
  let model := CenteredModel.prepare equation box
  let depth := model.sufficientDepth 1
  let initial := CenteredInspection.inspectPartition model (.leaf box)
  let partition := Box.Partition.bisect (Box.Partition.roundSchedule depth) box
  let refined := CenteredInspection.inspectPartition model partition
  match CenteredInspection.verifyPartition initial, CenteredInspection.verifyPartition refined with
  | .invalid index _, .valid _ =>
    match (initial.get index).2 with
    | .unresolved _ => 0 < depth
    | .certified _ _ => false
  | _, _ => false

#guard resolves

end TestPurelib.Geometry.ImplicitCenteredRegularity
