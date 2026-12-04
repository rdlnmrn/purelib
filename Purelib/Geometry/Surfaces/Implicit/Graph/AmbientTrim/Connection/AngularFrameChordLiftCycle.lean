module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordLiftRaw
-- The completed affine word uses the same actual closed-port connector cancellation.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.TangentFrameGridCycle
import Purelib.Data.Fin.Check
import Purelib.Data.Vector.Dependent

/-! # Complete signed lift of the actual original contact chord word -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

namespace ContactChordWord

variable {level height : Sparse Rational 2} {grid : Quadrature}

/-- The two actual connector scans have the same signed lift on identical physical tags. -/
private theorem connector_turn {first last : Canonical} (same : first = last)
    (before : Comparison (Comparison.raySegment
      (contactRawRay level first) (contactFrameJet level height grid first).1) 1)
    (after : Comparison (Comparison.raySegment
      (contactRawRay level last) (contactFrameJet level height grid last).1) 1) :
    before.traversal.turn = after.traversal.turn := by
  cases same
  exact Comparison.turn_eq before after

/-- A closed physical tag word has identical raw and calibrated total signed turns.

Each actual word carries its original raw and framed affine scans. The
existing frame-square relations remove the two retained connector lifts at
each shared point, including the closing pair of the original occurrences.
-/
public theorem closedTurn_eq_raw {Item : Type} {first last : Item → Canonical} {inside : Item → List Canonical}
    {items : List Item} {anchor : Canonical}
    (path : PathEndpoints first last items anchor anchor)
    (word : ∀ index, ContactChordWord level height grid (last index) (first index) (inside index)) :
    let positive : (0 : Rational) < 1 := by decide +kernel
    Lifted.sum positive (fun index => framedTurn (word index)) items =
      Lifted.sum positive (fun index => rawTurn (word index)) items := by
  let positive : (0 : Rational) < 1 := by decide +kernel
  let entry (index : Item) := (entryScan (word index)).traversal.turn
  let exit (index : Item) := (exitScan (word index)).traversal.turn.inverse
  let raw (index : Item) := rawTurn (word index)
  let framed (index : Item) := framedTurn (word index)
  have seam (left right : Item) (same : last left = first right) : exit left = (entry right).inverse :=
    congrArg Lifted.inverse (connector_turn same (exitScan (word left)) (entryScan (word right)))
  have cancelled := frameConnectors_close positive entry exit seam path
  have localTurn (index : Item) (_ : index ∈ items) :
      Lifted.compose (entry index) (Lifted.compose (framed index) (exit index)) = raw index := by
    let finish := (exitScan (word index)).traversal.turn
    have relation := congrArg (fun turn => Lifted.compose turn finish.inverse) (turn_eq (word index))
    calc
      _ = Lifted.compose (Lifted.compose (entry index) (framed index)) (exit index) :=
        (Lifted.compose_assoc _ _ _).symm
      _ = Lifted.compose (Lifted.compose (raw index) finish) finish.inverse := relation
      _ = raw index := by rw [Lifted.compose_assoc, Lifted.compose_inverse, Lifted.compose_zero]
  have outer := Lifted.sum_congr positive items
    (fun index => Lifted.compose (entry index) (Lifted.compose (framed index) (exit index))) raw localTurn
  rw [Lifted.sum_compose, Lifted.sum_compose] at outer
  have cancel :
      Lifted.compose (Lifted.sum positive entry items)
        (Lifted.compose (Lifted.sum positive framed items) (Lifted.sum positive exit items)) =
        Lifted.sum positive framed items := by
    rw [Lifted.compose_comm (Lifted.sum positive framed items), ← Lifted.compose_assoc, cancelled,
      Lifted.zero_compose]
  exact cancel.symm.trans outer

end ContactChordWord

namespace ContactLoop

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Fin (Check)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {contactDepth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip contactDepth} {seed : Fin bank.rows.length} {table : List bank.Endpoints}
variable {seen : bank.Discovery seed table} {cycle : Cycle seen} {clocks : Clocks cycle}
variable {clockDepth rootDepth terminalDepth terminalRoot : Nat}
variable (schedules : ClockSchedules cycle clocks clockDepth rootDepth terminalDepth terminalRoot)
variable (grid : Quadrature)

/-- The original schedule's complete signed preparation keeps each original arc's actual checks. -/
public abbrev FramedWordAttempts := DependentVector (fun index : Fin cycle.word.length =>
  ContactChordWord.Attempts (ambientTrimPolynomial height normal ambient) height grid
    ((cycle.word.get index).2.port true).tag ((cycle.word.get index).2.port false).tag
    (schedules index).chordInteriorTags)

/-- One complete prepared chronological word of genuine framed sample chords on each original arc. -/
public abbrev FramedWords := DependentVector (fun index : Fin cycle.word.length =>
  ContactChordWord (ambientTrimPolynomial height normal ambient) height grid
    ((cycle.word.get index).2.port true).tag ((cycle.word.get index).2.port false).tag
    (schedules index).chordInteriorTags)

/-- Run the bounded original reference checks for every arc and retain both original port connections. -/
public def readFramedWordAttempts : FramedWordAttempts schedules grid :=
  DependentVector.ofFn fun index => (schedules index).readChordWord height grid

/-- Adopt precisely all the supplied ready arc words, or retain a proved unresolved original arc. -/
public def adoptFramedWords (attempts : FramedWordAttempts schedules grid) :
    Sum (FramedWords schedules grid)
      {arc : Fin cycle.word.length // (ContactChordWord.ready? (attempts.get arc)).isSome = false} := by
  let found := DependentVector.ofFn fun index : Fin cycle.word.length => ContactChordWord.ready? (attempts.get index)
  have original := DependentVector.ofFn_get
    (fun index : Fin cycle.word.length => ContactChordWord.ready? (attempts.get index))
  exact match Check.check (fun index : Fin cycle.word.length => (found.get index).isSome = true) with
  | .invalid arc failed => .inr ⟨arc, by
      have absent : (found.get arc).isSome = false := by
        cases recorded : (found.get arc).isSome with
        | false => rfl
        | true => exact False.elim (failed recorded)
      exact (congrArg Option.isSome (original arc)).symm.trans absent⟩
  | .valid paid => .inl (DependentVector.ofFn fun index => (found.get index).get (paid index))

/-- The full signed cycle reads the original affine chords, including both genuine port connectors. -/
@[expose] public def framedWordTurn (words : FramedWords schedules grid) : Lifted (1 : Rational) :=
  Lifted.sum (by decide +kernel) (fun index => ContactChordWord.framedTurn (words.get index))
    (List.ofFn fun index : Fin cycle.word.length => index)

/-- These actual signed affine scans recover the original tangent winding on the complete closed contact cycle.

The genuine central samples, terminal samples, terminal finish and both
physical port tags occur in every arc word. Their local strict half-planes
cancel the internal frame connectors, and actual closed port incidence
cancels the exterior connectors. The remaining raw scans agree with the
same original directed tangent chords.
-/
public theorem framedWordTurn_eq_winding (words : FramedWords schedules grid) :
    framedWordTurn schedules grid words = Lifted.integerTurns (by decide +kernel) cycle.tangentWinding := by
  let positive : (0 : Rational) < 1 := by decide +kernel
  let items := List.ofFn (fun index : Fin cycle.word.length => index)
  let arc (index : Fin cycle.word.length) := cycle.word.get index
  let raw (index : Fin cycle.word.length) := ContactChordWord.rawTurn (words.get index)
  obtain ⟨_, keyPath⟩ := seen.closedWord_path cycle.closed
  obtain ⟨_, tagPath⟩ := ContactWord.tagCycle keyPath
  have framed := ContactChordWord.closedTurn_eq_raw tagPath.indexed (fun index => words.get index)
  have exactRaw : Lifted.sum positive raw items = cycle.tangentTurn :=
    Lifted.sum_congr positive items raw (fun index => (contactTangentComparison (arc index).2).val.traversal.turn)
      (fun index _ => (schedules index).chordWord_rawTurn (words.get index))
  exact framed.trans (exactRaw.trans cycle.tangentTurn_eq_winding)

end ContactLoop

end Purelib.Geometry.Surfaces.Implicit.Graph
