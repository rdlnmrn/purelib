module

public import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone
public import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.ContactIncidence.Ordinate
import Purelib.Data.Fin
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Square.Sphere
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Tactic.Ring
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Triangulation.Link

/-!
# Slide an original atlas contact to a shared vertex

Each side contact moves in its original paired clock. Its two native
queries keep their own chart parameters and still meet along the entire
slide, including the collapsed reciprocal apex when that is the anchor.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ContactSlide

open Purelib.Data.Fin (cases_induction)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Projective.Line (Proj)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- Interpolate two original bounded chart clocks in their common unit domain. -/
@[expose] def interpolate (first last time : UnitParameter) : UnitParameter :=
  ⟨first.val + time.val * (last.val - first.val),
    Box.coordinate_between first.property last.property time.property⟩

/-- Zero interpolation retains the original starting clock. -/
theorem interpolate_zero (first last : UnitParameter) :
    interpolate first last ⟨0, by decide, by decide⟩ = first := by
  apply Subtype.ext
  change first.val + 0 * (last.val - first.val) = first.val
  ring1

/-- Full interpolation retains the original finishing clock. -/
theorem interpolate_one (first last : UnitParameter) :
    interpolate first last ⟨1, by decide, by decide⟩ = last := by
  apply Subtype.ext
  change first.val + 1 * (last.val - first.val) = last.val
  ring1

/-- Interpolating a stationary native clock leaves it unchanged. -/
theorem interpolate_self (value time : UnitParameter) : interpolate value value time = value := by
  apply Subtype.ext
  change value.val + time.val * (value.val - value.val) = value.val
  ring1

/-- Native side reversal commutes with interpolation of its two original side clocks. -/
private theorem interpolate_reverse (first last time : UnitParameter) :
    interpolate (reverseTime first) (reverseTime last) time = reverseTime (interpolate first last time) := by
  apply Subtype.ext
  change 1 - first.val + time.val * ((1 - last.val) - (1 - first.val)) =
    1 - (first.val + time.val * (last.val - first.val))
  ring1

/-- Interpolate within the original two-clock domain of a single face. -/
@[expose] def interpolateClocks (first last : UnitParameter × UnitParameter) (time : UnitParameter) :
    UnitParameter × UnitParameter :=
  (interpolate first.1 last.1 time, interpolate first.2 last.2 time)

/-- The zero scale keeps both original starting clock coordinates. -/
theorem interpolateClocks_zero (first last : UnitParameter × UnitParameter) :
    interpolateClocks first last ⟨0, by decide, by decide⟩ = first :=
  Prod.ext (interpolate_zero first.1 last.1) (interpolate_zero first.2 last.2)

/-- The full scale keeps both original finishing clock coordinates. -/
theorem interpolateClocks_one (first last : UnitParameter × UnitParameter) :
    interpolateClocks first last ⟨1, by decide, by decide⟩ = last :=
  Prod.ext (interpolate_one first.1 last.1) (interpolate_one first.2 last.2)

/-- Face interpolation on one actual side is interpolation of that side's own native clock. -/
private theorem sideClocks_interpolate (side : Fin 3) (first last time : UnitParameter) :
    interpolateClocks (sideClocks side first) (sideClocks side last) time =
      sideClocks side (interpolate first last time) := by
  refine cases_induction ?_ (fun following => ?_) side
  · exact Prod.ext rfl (interpolate_self ⟨0, by decide, by decide⟩ time)
  · refine cases_induction ?_ (fun remaining => ?_) following
    · exact Prod.ext (interpolate_self ⟨1, by decide, by decide⟩ time) rfl
    · refine cases_induction ?_ (fun empty => ?_) remaining
      · exact Prod.ext (interpolate_reverse first last time) (interpolate_self ⟨1, by decide, by decide⟩ time)
      · exact (Nat.not_lt_zero _ empty.isLt).elim

/-- Read the same original shared side as its common clock moves to zero. -/
@[expose] def timeAt (time scale : UnitParameter) : UnitParameter := FaceCone.radialClock scale time

/-- The full slide scale reads the supplied original contact clock. -/
theorem timeAt_one (time : UnitParameter) : timeAt time ⟨1, by decide, by decide⟩ = time :=
  FaceCone.radialClock_one time

/-- The zero slide scale reads the original starting vertex of the positive occurrence. -/
theorem timeAt_zero (time : UnitParameter) :
    timeAt time ⟨0, by decide, by decide⟩ = ⟨0, by decide, by decide⟩ :=
  FaceCone.radialClock_zero time

/-- Interpolating toward the anchored corner in either face stays on the same actual paired side.

Both coordinates use that face's original sign. A single shared time
supplies the source and the exact reversed mate at every scale.
-/
theorem pairClocks_interpolate (pair : Sphere.SidePair) (reversed : Bool) (time scale : UnitParameter) :
    interpolateClocks (pairClocks pair reversed ⟨0, by decide, by decide⟩)
        (pairClocks pair reversed time) scale = pairClocks pair reversed (timeAt time scale) := by
  let zero : UnitParameter := ⟨0, by decide, by decide⟩
  let localTime := fun t : UnitParameter => if reversed then reverseTime t else t
  let side := (Sphere.pairOccurrence pair reversed).2
  have scaled : interpolate zero time scale = timeAt time scale := by
    apply Subtype.ext
    change (0 : Rational) + scale.val * (time.val - 0) = scale.val * time.val
    ring1
  have localRead : interpolate (localTime zero) (localTime time) scale = localTime (timeAt time scale) := by
    unfold localTime
    cases reversed
    · exact scaled
    · exact (interpolate_reverse zero time scale).trans (congrArg reverseTime scaled)
  exact (congrArg₂ (fun first last => interpolateClocks first last scale)
    (pairClocks_eq pair reversed zero) (pairClocks_eq pair reversed time)).trans
      ((sideClocks_interpolate side (localTime zero) (localTime time) scale).trans
        ((congrArg (sideClocks side) localRead).trans (pairClocks_eq pair reversed (timeAt time scale)).symm))

/-- Read the chosen endpoint's original corner position in either incident face.

The positive side starts at this vertex, and the original opposite side
finishes there. Its next corner retains the same opposite face.
-/
@[expose] def anchorPosition (pair : Sphere.SidePair) (reversed : Bool) : Fin 3 :=
  let side := (Sphere.pairOccurrence pair reversed).2
  if reversed then Corner.nextPosition side else side

/-- The shared slide anchor is the positive occurrence's actual starting vertex. -/
@[expose] def anchor (saved : LinearCharts curve degree) (pair : Sphere.SidePair) : Fin 5 :=
  (saved.chartCorner (Sphere.pairOccurrence pair false)).vertex

/-- The opposite occurrence has its original reversed edge in the saved manifold. -/
theorem opposite_edge (saved : LinearCharts curve degree) (pair : Sphere.SidePair) :
    (saved.chartCorner (Sphere.pairOccurrence pair true)).edge =
      (saved.chartCorner (Sphere.pairOccurrence pair false)).edge.reverse :=
  saved.prepareTopology.2.property.incidence.mate_edge _ _ (saved.prepareTopology_pair_mate pair false)

/-- Both local anchor positions have the same actual global vertex in the retained face bank. -/
theorem anchor_vertex (saved : LinearCharts curve degree) (pair : Sphere.SidePair) (reversed : Bool) :
    (saved.chartCorner ((Sphere.pairOccurrence pair reversed).1, anchorPosition pair reversed)).vertex =
      anchor saved pair := by
  cases reversed with
  | false => rfl
  | true => exact congrArg OrientedEdge.finish (opposite_edge saved pair)

/-- The original two independently retained contact queries at one scale of the slide. -/
def prepare (saved : LinearCharts curve degree) (pair : Sphere.SidePair) (time scale : UnitParameter) :
    (queries : saved.PairQueries pair (timeAt time scale)) × PairComparison pair (timeAt time scale) queries :=
  saved.prepareContact pair (timeAt time scale)

/-- Both original face maps at a shared contact clock read the same physical point.

The side router selects the supplied pair's positive occurrence and its
original opposite. The latter retains the reversed native side clock.
-/
theorem ordinate (saved : LinearCharts curve degree) (pair : Sphere.SidePair) (time : UnitParameter) :
    (saved.faceOrdinate (Sphere.pairOccurrence pair false).1 (pairClocks pair false time)).Equivalent
      (saved.faceOrdinate (Sphere.pairOccurrence pair true).1 (pairClocks pair true time)) := by
  let first := Sphere.pairOccurrence pair false
  let last := Sphere.pairOccurrence pair true
  have routed := SphereContact.sideOrdinate_equivalent saved first time
  have decoded : Sphere.sidePair first = (pair, false) := Sphere.sidePair_pairOccurrence pair false
  change (saved.faceOrdinate first.1 (sideClocks first.2 time)).Equivalent
    (saved.faceOrdinate (Sphere.pairOccurrence (Sphere.sidePair first).1 (!((Sphere.sidePair first).2))).1
      (sideClocks (Sphere.pairOccurrence (Sphere.sidePair first).1 (!((Sphere.sidePair first).2))).2
        (reverseTime time))) at routed
  rewrite [decoded] at routed
  have positive : pairClocks pair false time = sideClocks first.2 time := pairClocks_eq pair false time
  have negative : pairClocks pair true time = sideClocks last.2 (reverseTime time) := pairClocks_eq pair true time
  exact Eq.mpr (congrArg₂ Proj.Equivalent (congrArg (saved.faceOrdinate first.1) positive)
    (congrArg (saved.faceOrdinate last.1) negative)) routed

/-- At every scale both native prepared readings still represent the same original side point. -/
theorem prepare_ordinate (saved : LinearCharts curve degree) (pair : Sphere.SidePair) (time scale : UnitParameter) :
    let actual := prepare saved pair time scale
    actual.1.1.ordinate.Equivalent actual.1.2.ordinate :=
  let actual := prepare saved pair time scale
  Eq.mpr (congrArg₂ Proj.Equivalent actual.1.1.ordinate_eq actual.1.2.ordinate_eq)
    (ordinate saved pair (timeAt time scale))

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ContactSlide
