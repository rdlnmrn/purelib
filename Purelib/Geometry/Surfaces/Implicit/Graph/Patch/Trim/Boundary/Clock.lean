module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary
import Purelib.Data.Rat.Interval.Arithmetic.Width

/-! # Original clock spans and terminal enclosures at adjacent-wall trim crossings -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Adjacent

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}
variable {patch : Patch equation box normal} {slopes : Slopes patch trim} {observed : Observation slopes}

/-- The wall spanning the selected clock supplies the terminal joint crossing. -/
@[expose] public def terminalWall (saved : Adjacent observed) (firstClock : Bool) : WallChoice observed firstClock :=
  match firstClock with
  | true => saved.first
  | false => saved.last

/-- The other wall fixes the clock exactly at the original entry face. -/
public def entrySide (saved : Adjacent observed) (firstClock : Bool) : Bool :=
  (saved.terminalWall (!firstClock)).upper

/-- The initial clock is the original transverse endpoint at that entry face. -/
public def entryTime (saved : Adjacent observed) (firstClock : Bool) : Rational :=
  box.endpoint (clockAxis normal firstClock) (saved.entrySide firstClock)

/-- Use the terminal enclosure endpoint closest to the original entry face. -/
public def terminalTime (entryUpper : Bool) (exit : Bounds) : Rational :=
  if entryUpper then exit.upper else exit.lower

/-- The central interval stops at the inner endpoint of the actual terminal crossing bracket.

The same interval is used in either clock orientation. Its traversal
starts at the designated original entry wall.
-/
public def centralSpan (saved : Adjacent observed) (firstClock : Bool) {exit : Bounds}
    (crossing : (slopes.slice firstClock (saved.terminalWall firstClock).upper).TransverseBracket exit) : Bounds :=
  let original := box.axis (clockAxis normal firstClock)
  let inside := crossing.in_axis
  if saved.entrySide firstClock then
    ⟨exit.upper, original.upper, inside.2⟩
  else
    ⟨original.lower, exit.lower, inside.1⟩

/-- The central span stays in the original clock interval. -/
public theorem centralSpan_refines (saved : Adjacent observed) (firstClock : Bool) {exit : Bounds}
    (crossing : (slopes.slice firstClock (saved.terminalWall firstClock).upper).TransverseBracket exit) :
    (saved.centralSpan firstClock crossing).Refines (box.axis (clockAxis normal firstClock)) := by
  have inside := crossing.in_axis
  unfold centralSpan
  dsimp only
  split
  · exact ⟨inside.1.trans exit.valid, le_rfl⟩
  · exact ⟨le_rfl, exit.valid.trans inside.2⟩

/-- The selected original entry clock and the retained terminal tag are the central span endpoints. -/
public theorem centralSpan_endpoints (saved : Adjacent observed) (firstClock : Bool) {exit : Bounds}
    (crossing : (slopes.slice firstClock (saved.terminalWall firstClock).upper).TransverseBracket exit) :
    let central := saved.centralSpan firstClock crossing
    if saved.entrySide firstClock then
      central.upper = saved.entryTime firstClock ∧ central.lower = terminalTime true exit
    else
      central.lower = saved.entryTime firstClock ∧ central.upper = terminalTime false exit := by
  dsimp only [centralSpan, entryTime]
  cases read : saved.entrySide firstClock
  · change _ ∧ _
    exact ⟨(Box.endpoint_lower _ _).symm, rfl⟩
  · change _ ∧ _
    exact ⟨(Box.endpoint_upper _ _).symm, rfl⟩

/-- The unpaid terminal clock length is bounded by the width of the same retained exit bracket.

The exit uses the original joint equations and physical wall. Its
refinement can be chosen independently of the central quadrature.
-/
public theorem terminal_gap_le (saved : Adjacent observed) (firstClock : Bool) {exit : Bounds}
    (crossing : (slopes.slice firstClock (saved.terminalWall firstClock).upper).TransverseBracket exit)
    {root : Fin 3 → Rational}
    (joint : (slopes.slice firstClock (saved.terminalWall firstClock).upper).JointRoot root) :
    Fraction.abs (root (clockAxis normal firstClock) - terminalTime (saved.entrySide firstClock) exit) ≤
      exit.width := by
  have inExit := crossing.covers joint
  have endIn : exit.Contains (terminalTime (saved.entrySide firstClock) exit) := by
    unfold terminalTime
    split
    · exact ⟨exit.valid, le_rfl⟩
    · exact ⟨le_rfl, exit.valid⟩
  exact Bounds.abs_sub_le_width inExit endIn

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Adjacent
