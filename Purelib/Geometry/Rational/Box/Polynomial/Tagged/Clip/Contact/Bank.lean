module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Seam

/-! # Oriented incidence of the original finite contact observations -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

/-- One retained original clip occurrence with the actual result of its local boundary test. -/
public abbrev ContactRow (model : Sparse Rational 2) (source : Canonical → Rational) (depth : Nat) :=
  Σ cell : ClipCell model source, ContactOutcome cell depth

set_option genInjectivity false in
/-- An admitted arc attached to its original local-result occurrence. -/
public structure ContactOccurrence {model : Sparse Rational 2} {source : Canonical → Rational} {depth : Nat}
    (rows : List (ContactRow model source depth)) where
  /-- The index of the original retained result. -/
  index : Fin rows.length
  /-- The actual original pivot selected for this result. -/
  axis : Axis
  /-- The admitted original local arc. -/
  arc : ContactArc (rows.get index).1 axis depth
  /-- The original local check returned that very arc. -/
  arc_eq : (rows.get index).2 = .admitted axis arc

namespace ContactOccurrence

variable {model : Sparse Rational 2} {source : Canonical → Rational} {depth : Nat}
variable (rows : List (ContactRow model source depth))

/-- Read the admitted arc, if any, of the specified original result. -/
private def atIndex (index : Fin rows.length) : Option (ContactOccurrence rows) :=
  match outcome : (rows.get index).2 with
  | .admitted axis arc => some ⟨index, axis, arc, outcome⟩
  | .resolved _ | .collapsed _ _ | .unresolved _ _ _ => none

/-- Enumerate admitted original arcs in the retained local-result order. -/
public def collect : List (ContactOccurrence rows) := (List.ofFn (atIndex rows)).filterMap id

end ContactOccurrence

set_option genInjectivity false in
/-- A directed entry or exit of an original admitted contact occurrence. -/
public structure ContactEnd {model : Sparse Rational 2} {source : Canonical → Rational} {depth : Nat}
    (rows : List (ContactRow model source depth)) where
  /-- The original indexed arc and its local proof. -/
  occurrence : ContactOccurrence rows
  /-- True for the exit in the original boundary orientation. -/
  exit : Bool

namespace ContactEnd

variable {model : Sparse Rational 2} {source : Canonical → Rational} {depth : Nat}
variable {rows : List (ContactRow model source depth)} (point : ContactEnd rows)

/-- The general endpoint order retains both ends of every original arc. -/
public def collect (rows : List (ContactRow model source depth)) : List (ContactEnd rows) :=
  (ContactOccurrence.collect rows).flatMap fun arc => [⟨arc, false⟩, ⟨arc, true⟩]

/-- The selected endpoint's actual geometric side on its original leaf. -/
@[expose] public def upper : Bool :=
  point.occurrence.arc.directedSide point.exit

/-- The original coordinate interval of the actual edge carrying this endpoint. -/
@[expose] public def span : Bounds :=
  axisSpan point.occurrence.axis (rows.get point.occurrence.index).1.sample.box

/-- The same transverse coordinate used by the original endpoint bracket. -/
@[expose] public def clock : Rational :=
  point.occurrence.arc.sideClock point.upper

/-- The endpoint uses the actual retained original root interval. -/
@[expose] public def interval : Bounds :=
  (point.occurrence.arc.sideBracket point.upper).interval

/-- The exact clock identifies an endpoint on the original outer rectangle. -/
@[expose] public def OnOuterEdge (root : Box) : Prop :=
  let transverse := axisSpan point.occurrence.axis.other root
  point.clock = transverse.lower ∨ point.clock = transverse.upper

/-- A pair of endpoints can still meet on the same collinear side. -/
@[expose] public def MayMeet (other : ContactEnd rows) : Prop :=
  point.occurrence.index ≠ other.occurrence.index ∧ point.exit ≠ other.exit ∧
    point.clock = other.clock ∧ point.upper ≠ other.upper ∧
    point.interval.lower ≤ other.span.upper ∧ other.span.lower ≤ point.interval.upper ∧
    other.interval.lower ≤ point.span.upper ∧ point.span.lower ≤ other.interval.upper

/-- The two concrete pivot indices distinguish their original coordinate axes. -/
private theorem axis_eq_of_index {axis other : Axis} (equal : axisIndex axis = axisIndex other) : axis = other := by
  cases axis <;> cases other
  · rfl
  · exact False.elim ((by decide +kernel : (0 : Fin 2) ≠ 1) equal)
  · exact False.elim ((by decide +kernel : (1 : Fin 2) ≠ 0) equal)
  · rfl

/-- The original second bracket is viewed on the same coordinate axis for the exact seam check. -/
@[expose] public def SharesEdge (other : ContactEnd rows)
    (same : point.occurrence.axis = other.occurrence.axis) : Prop :=
  ContactArc.Aligned point.occurrence.arc point.upper (same.symm ▸ other.occurrence.arc) other.upper

set_option genInjectivity false in
/-- The two directed endpoint candidates contain a checked shared original root or unresolved corner placement. -/
public inductive PairCheck (other : ContactEnd rows)
  | paired (axis : point.occurrence.axis = other.occurrence.axis)
      (possible : point.MayMeet other) (shared : point.SharesEdge other axis)
  | unseparated (axis : point.occurrence.axis = other.occurrence.axis)
      (possible : point.MayMeet other) (unproved : ¬ point.SharesEdge other axis)

/-- Check one actual pair and retain all still possible corner placements. -/
public def testPair (other : ContactEnd rows) : Option (point.PairCheck other) :=
  if pivot : axisIndex point.occurrence.axis = axisIndex other.occurrence.axis then
    let same := axis_eq_of_index pivot
    letI : Decidable (point.MayMeet other) := by unfold MayMeet; infer_instance
    if possible : point.MayMeet other then
      letI : Decidable (point.SharesEdge other same) := by unfold SharesEdge; infer_instance
      if shared : point.SharesEdge other same then some (.paired same possible shared)
      else some (.unseparated same possible shared)
    else none
  else none

/-- Every candidate retains the original other occurrence and its exact result. -/
public abbrev Partner := Σ other : ContactEnd rows, point.PairCheck other

/-- Enumerate partners in the same order as the original endpoint bank. -/
public def partners (endpoints : List (ContactEnd rows)) : List point.Partner :=
  endpoints.filterMap fun other => (point.testPair other).map fun checked => ⟨other, checked⟩

/-- True when the original geometric placement remains unresolved by the computed brackets. -/
@[expose] public def Partner.unseparated (entry : point.Partner) : Bool :=
  match entry.2 with
  | .paired .. => false
  | .unseparated .. => true

/-- A return attempt names the same original indexed occurrence and orientation. -/
@[expose] public def returnsTo (other : ContactEnd rows) : List point.Partner → Bool
  | [⟨target, .paired ..⟩] =>
    decide (target.occurrence.index = other.occurrence.index ∧ target.exit = other.exit)
  | _ => false

set_option genInjectivity false in
/-- The observed finite incidence decision retains its exact attempted list and original geometry. -/
public inductive Incidence (root : Box) (endpoints : List (ContactEnd rows))
  | outer (edge : point.OnOuterEdge root)
  | unmatched (empty : point.partners endpoints = [])
  | paired (other : ContactEnd rows) (axis : point.occurrence.axis = other.occurrence.axis)
      (possible : point.MayMeet other) (shared : point.SharesEdge other axis)
      (unique : point.partners endpoints = [⟨other, .paired axis possible shared⟩])
      (reciprocal : other.returnsTo point (other.partners endpoints) = true)
  | reciprocalUnresolved (other : ContactEnd rows) (axis : point.occurrence.axis = other.occurrence.axis)
      (possible : point.MayMeet other) (shared : point.SharesEdge other axis)
      (unique : point.partners endpoints = [⟨other, .paired axis possible shared⟩])
      (attempts : List other.Partner) (attempts_eq : attempts = other.partners endpoints)
      (unproved : ¬ other.returnsTo point attempts = true)
  | unseparated (attempts : List point.Partner) (attempts_eq : attempts = point.partners endpoints)
      (pending : attempts.any (Partner.unseparated point) = true)
  | ambiguous (attempts : List point.Partner) (attempts_eq : attempts = point.partners endpoints)
      (multiple : 2 ≤ attempts.length) (allPlaced : attempts.any (Partner.unseparated point) = false)

/-- Inspect an original directed endpoint in the supplied complete finite bank. -/
public def inspect (root : Box) (endpoints : List (ContactEnd rows)) : point.Incidence root endpoints :=
  letI : Decidable (point.OnOuterEdge root) := by unfold OnOuterEdge; infer_instance
  if outside : point.OnOuterEdge root then .outer outside
  else
    let attempts := point.partners endpoints
    if pending : attempts.any (Partner.unseparated point) = true then .unseparated attempts rfl pending
    else
      have allPlaced : attempts.any (Partner.unseparated point) = false :=
        match result : attempts.any (Partner.unseparated point) with
        | false => rfl
        | true => False.elim (pending result)
      match saved : attempts with
      | [] => .unmatched saved
      | [⟨other, .paired axes possible shared⟩] =>
        let backwards := other.partners endpoints
        if returns : other.returnsTo point backwards = true then
          .paired other axes possible shared saved returns
        else .reciprocalUnresolved other axes possible shared saved backwards rfl returns
      | [⟨_, .unseparated ..⟩] => False.elim (pending rfl)
      | first :: second :: tail =>
        .ambiguous (first :: second :: tail) saved.symm (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) allPlaced

end ContactEnd

set_option genInjectivity false in
/-- The exact original contact bank and its detected directed endpoint incidences.

Every unresolved leaf remains in the original row word. Accepted local
arcs retain their original row indices. Every actual entry and exit is
tested against the same finite endpoint bank. Successful seams must
return to the same original end in both directions. Unresolved,
ambiguous, or nonreciprocal attempts retain their geometric evidence.
-/
public structure ContactBank {root : Box} {mesh : Mesh root} {model : Sparse Rational 2}
    {source : Canonical → Rational} {original : Observation mesh source}
    (saved : ClipObservation original model) (depth : Nat) where
  /-- The original contact rows, including obstacles to local admission. -/
  rows : List (ContactRow model source depth)
  /-- The rows were inspected on the actual retained clip observation. -/
  rows_eq : rows = saved.inspectContacts depth
  /-- The two actual directed ends of the admitted original rows. -/
  endpoints : List (ContactEnd rows)
  /-- The ends follow the original oriented arc order. -/
  endpoints_eq : endpoints = ContactEnd.collect rows
  /-- Each original end's exact incidence attempt. -/
  incidence : List (Σ point : ContactEnd rows, point.Incidence root endpoints)
  /-- All incidence attempts consume the same ordered original endpoint bank. -/
  incidence_eq : incidence = endpoints.map (fun point => ⟨point, point.inspect root endpoints⟩)

/-- Build and inspect the actual oriented boundary bank of the retained area clip. -/
public def ClipObservation.contactBank {root : Box} {mesh : Mesh root} {model : Sparse Rational 2}
    {source : Canonical → Rational} {original : Observation mesh source}
    (saved : ClipObservation original model) (depth : Nat) : ContactBank saved depth :=
  let rows := saved.inspectContacts depth
  let endpoints := ContactEnd.collect rows
  ⟨rows, rfl, endpoints, rfl, endpoints.map (fun point => ⟨point, point.inspect root endpoints⟩), rfl⟩

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
