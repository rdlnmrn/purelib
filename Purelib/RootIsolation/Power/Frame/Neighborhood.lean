module

public import Purelib.RootIsolation.Power.Frame.Move
public import Purelib.RootIsolation.Power.Track.Neighborhood
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.List.OfFn.Basic

/-!
# Common polynomial-coordinate neighborhoods of retained power frames

One observation cache serves the original complete occurrence frame. Each
original track's neighborhood is materialized once, and the minimum of their
positive radii gives a common box. Every point of an affine segment between
contained endpoints pays every original root-boundary clearance.
-/

public section

namespace Purelib.RootIsolation.Power.Frame

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {degree : Nat.Positive.RootDegree} {count : Nat}
  {site : ObservationNeighborhood polynomial count}
  {nonzero : polynomial.eval site.center ≠ 0}

/-- A stored neighborhood for each original occurrence and a common positive coordinate radius.

The dependent view retains the original observation and frame as parameters.
Its scalar radius is stored with the bounds linking it to every materialized
original-track neighborhood; coordinate queries do not rebuild those entries.
-/
@[expose] def Neighborhood (frame : Frame nonzero degree) : Type 1 :=
  (entries : Vector.DependentVector fun index =>
    Track.Neighborhood polynomial degree site (frame.owners index).2) ×
    {radius : Fraction.Rational // 0 < radius ∧ ∀ index, radius ≤ (entries.get index).radius}

namespace Neighborhood

variable {frame : Frame nonzero degree}

/-- Read the same stored local neighborhood of an original frame occurrence. -/
@[expose] def owner (neighborhood : Neighborhood frame) (index : Fin degree.value) :
    Track.Neighborhood polynomial degree site (frame.owners index).2 :=
  neighborhood.1.get index

/-- Read the retained common coordinate radius. -/
@[expose] def radius (neighborhood : Neighborhood frame) : Fraction.Rational := neighborhood.2.val

/-- The retained common coordinate radius is positive. -/
theorem radius_positive (neighborhood : Neighborhood frame) : 0 < neighborhood.radius :=
  neighborhood.2.property.1

/-- The retained common radius fits each original owner's stored neighborhood. -/
theorem radius_le_owner (neighborhood : Neighborhood frame) (index : Fin degree.value) :
    neighborhood.radius ≤ (neighborhood.owner index).radius := neighborhood.2.property.2 index

/-- Construct a common coordinate neighborhood using one observation and the same original frame tracks.

All per-owner radii are computed into one retained dependent vector. A finite
minimum of those stored radii is positive and pays every original clearance;
no new root isolation or occurrence frame is constructed.
-/
def ofFrame (site : ObservationNeighborhood polynomial count)
    {nonzero : polynomial.eval site.center ≠ 0}
    (frame : Frame nonzero degree) (atLeastTwo : 2 ≤ degree.value) : Neighborhood frame :=
  let entries := Vector.DependentVector.ofFn fun index =>
    Track.Neighborhood.ofTrack site (frame.owners index).2 atLeastTwo
  let radii := List.ofFn fun index => (entries.get index).radius
  let radius := Rat.List.Minimum.positiveMinimum radii
  have positive : 0 < radius := Rat.List.Minimum.positiveMinimum_pos radii (by
    intro value member
    obtain ⟨index, equal⟩ := Data.List.OfFn.Basic.mem_ofFn.mp member
    exact equal ▸ (entries.get index).radius_positive)
  have bounded : ∀ index, radius ≤ (entries.get index).radius := fun index =>
    Rat.List.Minimum.positiveMinimum_le_of_mem (Data.List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩)
  ⟨entries, radius, positive, bounded⟩

/-- The actual common coordinate box centered at the original observation. -/
@[expose] def box (neighborhood : Neighborhood frame) : Box :=
  Box.Square.Centered.BoxTransport.centeredBox site.center neighborhood.radius neighborhood.radius_positive.le

/-- The common coordinate box has positive width in both coordinates. -/
theorem box_proper (neighborhood : Neighborhood frame) : neighborhood.box.Proper :=
  centeredBox_proper site.center neighborhood.radius_positive

/-- The original frame's coordinate center belongs to the common box. -/
theorem center_inside (neighborhood : Neighborhood frame) : neighborhood.box.Contains site.center :=
  centeredBox_center site.center neighborhood.radius_positive.le

/-- The actual common box refines every original owner's retained neighborhood box. -/
theorem box_refines_owner (neighborhood : Neighborhood frame) (index : Fin degree.value) :
    neighborhood.box.Refines (neighborhood.owner index).box :=
  centeredBox_refines site.center neighborhood.radius_positive.le
    (neighborhood.owner index).radius_positive.le (neighborhood.radius_le_owner index)

/-- Polynomial evaluation is nonzero at every actual common-box coordinate. -/
theorem parameter_nonzero (neighborhood : Neighborhood frame) {point : Gaussian.Basic.Canonical}
    (inside : neighborhood.box.Contains point) : polynomial.eval point ≠ 0 :=
  (neighborhood.owner ⟨0, degree.positive⟩).parameter_nonzero
    ((neighborhood.box_refines_owner ⟨0, degree.positive⟩).contains inside)

/-- Every actual common-box polynomial value pays all original source-root boundary margins. -/
theorem movement_small (neighborhood : Neighborhood frame) {point : Gaussian.Basic.Canonical}
    (inside : neighborhood.box.Contains point) : MoveSmall frame (polynomial.eval point) :=
  fun index => (neighborhood.owner index).movement_small
    ((neighborhood.box_refines_owner index).contains inside)

/-- Every affine sample between two contained endpoints stays in the same common coordinate box. -/
theorem line_inside (neighborhood : Neighborhood frame) {start finish : Gaussian.Basic.Canonical}
    (startInside : neighborhood.box.Contains start) (finishInside : neighborhood.box.Contains finish)
    {parameter : Fraction.Rational} (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    neighborhood.box.Contains (Affine.line start (finish - start) parameter) :=
  Box.contains_line startInside finishInside inside

/-- The whole polynomial image of a contained affine segment pays every original root-boundary margin.

The budget concerns evaluation at each actual affine coordinate, rather than
interpolation between endpoint radicands. The same original observation and
root occurrences supply the bound for every displayed unit-interval sample.
-/
theorem line_movement_small (neighborhood : Neighborhood frame) {start finish : Gaussian.Basic.Canonical}
    (startInside : neighborhood.box.Contains start) (finishInside : neighborhood.box.Contains finish)
    {parameter : Fraction.Rational} (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    MoveSmall frame (polynomial.eval (Affine.line start (finish - start) parameter)) :=
  neighborhood.movement_small (neighborhood.line_inside startInside finishInside inside)

/-- Continue every same original root to a contained coordinate and classify it in the supplied original target frame.

The target frame is retained as supplied. One target elimination and the
materialized local transport rows share the proved whole-neighborhood budget.
-/
def move (neighborhood : Neighborhood frame) (separated : InitialSeparated frame)
    (point : Gaussian.Basic.Canonical) (inside : neighborhood.box.Contains point)
    {targetNonzero : polynomial.eval point ≠ 0} (target : Frame targetNonzero degree) : Move frame target :=
  Move.ofFrames (neighborhood.owner ⟨0, degree.positive⟩).degreeAtLeastTwo frame target separated
    (neighborhood.movement_small inside)

end Neighborhood

end Purelib.RootIsolation.Power.Frame
