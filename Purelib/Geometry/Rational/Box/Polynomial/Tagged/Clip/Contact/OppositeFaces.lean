module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Bank
public import Purelib.Topology.Chain.PathBoundary

/-! # The strictly advancing clock of opposite-face contour sweeps -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

namespace ContactArc

variable {model : Sparse Rational 2} {source : Canonical → Rational} {axis : Axis} {depth : Nat}
variable {cell : ClipCell model source} (arc : ContactArc cell axis depth)

/-- Apply the same clock orientation at either original end of an opposite-face sweep. -/
@[expose] public def orientedClock (exit : Bool) : Rational :=
  orientedValue arc.sweep.increasingClock (arc.sideClock (arc.directedSide exit))

/-- Every original opposite-face sweep strictly advances its signed transverse coordinate. -/
public theorem orientedClock_advance : arc.orientedClock false < arc.orientedClock true := by
  have strict : (axisSpan axis.other cell.sample.box).lower < (axisSpan axis.other cell.sample.box).upper := by
    cases axis
    · exact arc.sweep.proper.2
    · exact arc.sweep.proper.1
  unfold orientedClock directedSide
  cases sign : arc.sweep.increasingClock with
  | false =>
    change -(axisSpan axis.other cell.sample.box).upper < -(axisSpan axis.other cell.sample.box).lower
    exact Arithmetic.neg_lt_neg_direct strict
  | true =>
    change (axisSpan axis.other cell.sample.box).lower < (axisSpan axis.other cell.sample.box).upper
    exact strict

namespace Aligned

variable {other : ClipCell model source} {later : Nat} {next : ContactArc other axis later}

/-- A checked same-pivot seam preserves the signed original clock at its matched ends. -/
public theorem orientedClock_eq {firstExit lastExit : Bool}
    (shared : Aligned arc (arc.directedSide firstExit) next (next.directedSide lastExit)) :
    arc.orientedClock firstExit = next.orientedClock lastExit := by
  have sign : arc.sweep.increasingClock = next.sweep.increasingClock := by
    have original := shared.rising_eq
    cases axis
    · exact original
    · exact congrArg Bool.not original
  exact congrArg₂ orientedValue sign shared.1

end Aligned

end ContactArc

namespace ContactEnd

variable {model : Sparse Rational 2} {source : Canonical → Rational} {depth : Nat}
variable {rows : List (ContactRow model source depth)}

/-- The signed original clock of an indexed endpoint in the contact bank. -/
@[expose] public def orientedClock (point : ContactEnd rows) : Rational :=
  point.occurrence.arc.orientedClock point.exit

/-- Every certified match in the bank preserves the actual signed clock of its two occurrences. -/
public theorem orientedClock_eq {point other : ContactEnd rows}
    (axis : point.occurrence.axis = other.occurrence.axis) (shared : point.SharesEdge other axis) :
    point.orientedClock = other.orientedClock := by
  rcases point with ⟨⟨index, firstAxis, first, firstEq⟩, firstEnd⟩
  rcases other with ⟨⟨otherIndex, lastAxis, last, lastEq⟩, lastEnd⟩
  change firstAxis = lastAxis at axis
  cases axis
  exact ContactArc.Aligned.orientedClock_eq first shared

end ContactEnd

namespace ContactOccurrence

variable {model : Sparse Rational 2} {source : Canonical → Rational} {depth : Nat}
variable {rows : List (ContactRow model source depth)}

/-- The original signed clock at the entrance of an admitted bank arc. -/
@[expose] public def entryClock (arc : ContactOccurrence rows) : Rational := arc.arc.orientedClock false

/-- The original signed clock at the exit of an admitted bank arc. -/
@[expose] public def exitClock (arc : ContactOccurrence rows) : Rational := arc.arc.orientedClock true

/-- An ordered path along exact clock-preserving seams advances the signed clock on every nonempty word. -/
private theorem path_advances {word : List (ContactOccurrence rows)} {first last : Rational}
    (path : PathEndpoints entryClock exitClock word first last) :
    first ≤ last ∧ (word ≠ [] → first < last) := by
  induction path with
  | nil vertex =>
    exact ⟨le_rfl, fun nonempty => False.elim (nonempty rfl)⟩
  | @cons arc remaining finish retained next =>
    have advance := arc.arc.orientedClock_advance.trans_le next.1
    exact ⟨advance.le, fun _ => advance⟩

/-- Opposite-face admitted arcs and their clock-preserving seams cannot form a nonempty closed contour.

The obstruction holds for every finite cut tree and every bracket depth.
A closed interior contour needs additional local arcs whose entry and
exit can turn across adjacent box sides.
-/
public theorem no_closed_opposite_face_path {word : List (ContactOccurrence rows)} {clock : Rational}
    (nonempty : word ≠ []) (path : PathEndpoints entryClock exitClock word clock clock) : False :=
  (path_advances path).2 nonempty |>.2 le_rfl

end ContactOccurrence

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
