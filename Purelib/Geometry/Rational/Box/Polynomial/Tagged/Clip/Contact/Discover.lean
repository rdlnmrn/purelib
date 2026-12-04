module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Closed
import Purelib.Data.List.Membership
import Purelib.Data.List.Reverse

/-! # Discover the original closed mixed contact word from a retained seed -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.PieceBank

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {root : Box} {mesh : Mesh root} {model : Sparse Rational 2}
variable {source : Canonical → Rational} {original : Observation mesh source} {depth : Nat}
variable {saved : ClipObservation original model} (bank : PieceBank saved depth)

set_option genInjectivity false in
/-- The original arc occurrence and the two exact incidence keys read from its retained endpoints. -/
public structure Endpoints where
  /-- The original local-result index. -/
  index : Fin bank.rows.length
  /-- The indexed original local construction succeeded. -/
  ready : (bank.rows.get index).Ready
  /-- The exact original entering key. -/
  entry : ContactPort.Key × Bool
  /-- The exact original leaving key. -/
  exit : ContactPort.Key × Bool
  /-- The entering key reads the same actual admitted piece. -/
  entry_eq : entry = ContactWord.start ((bank.rows.get index).piece ready)
  /-- The leaving key reads the same actual admitted piece. -/
  exit_eq : exit = ContactWord.finish ((bank.rows.get index).piece ready)

/-- Read both original keys once for every admitted local occurrence. -/
public def endpoints : List bank.Endpoints :=
  (List.ofFn fun index : Fin bank.rows.length =>
    let row := bank.rows.get index
    if ready : row.Ready then
      let piece := row.piece ready
      some (⟨index, ready, ContactWord.start piece, ContactWord.finish piece, rfl, rfl⟩ : bank.Endpoints)
    else none).filterMap id

/-- Candidate entries with the same signed fiber, bracket and opposite-side token. -/
public def matchingEntries (table : List bank.Endpoints) (key : ContactPort.Key × Bool) :
    List (Fin bank.rows.length) :=
  (table.filter fun row => decide (row.entry = key)).map Endpoints.index

/-- Candidate exits evaluated from the same stored endpoint keys. -/
public def matchingExits (table : List bank.Endpoints) (key : ContactPort.Key × Bool) :
    List (Fin bank.rows.length) :=
  (table.filter fun row => decide (row.exit = key)).map Endpoints.index

set_option genInjectivity false in
/-- The original finite contact walk retains its stopped occurrence or checked closed original order. -/
public inductive Discovery (seed : Fin bank.rows.length) (table : List bank.Endpoints)
  | localUnresolved (reached : List (Fin bank.rows.length)) (index : Fin bank.rows.length)
      (unresolved : ¬ (bank.rows.get index).Ready)
  | outer (reached : List (Fin bank.rows.length)) (index : Fin bank.rows.length)
      (ready : (bank.rows.get index).Ready) (actual : ContactWord.OnOuter root ((bank.rows.get index).piece ready))
  | corner (reached : List (Fin bank.rows.length)) (index : Fin bank.rows.length)
      (ready : (bank.rows.get index).Ready) (unseparated : ¬ ContactWord.Placed ((bank.rows.get index).piece ready))
  | unmatched (reached : List (Fin bank.rows.length)) (index : Fin bank.rows.length)
      (ready : (bank.rows.get index).Ready)
      (absent : bank.matchingEntries table (ContactWord.finish ((bank.rows.get index).piece ready)) = [])
  | ambiguous (reached : List (Fin bank.rows.length)) (index : Fin bank.rows.length)
      (ready : (bank.rows.get index).Ready) (candidates : List (Fin bank.rows.length))
      (readback : candidates = bank.matchingEntries table (ContactWord.finish ((bank.rows.get index).piece ready)))
      (multiple : 2 ≤ candidates.length)
  | nonReciprocal (reached : List (Fin bank.rows.length)) (index next : Fin bank.rows.length)
      (ready : (bank.rows.get index).Ready)
      (forward : bank.matchingEntries table (ContactWord.finish ((bank.rows.get index).piece ready)) = [next])
      (back : bank.matchingExits table (ContactWord.finish ((bank.rows.get index).piece ready)) ≠ [index])
  | repeated (reached : List (Fin bank.rows.length)) (index : Fin bank.rows.length)
      (visited : index ∈ reached) (other : index ≠ seed)
  | exhausted (reached : List (Fin bank.rows.length)) (index : Fin bank.rows.length)
  | checked (order : List (Fin bank.rows.length)) (result : bank.OrderedOutcome order)
      (readback : result = bank.checkOrder order)

/-- An exact reciprocal check consumes the one finite original occurrence rather than deciding general list equality. -/
private def checkReturned {count : Nat} (index : Fin count) (returns : List (Fin count)) :
    Decidable (returns = [index]) :=
  match returns with
  | [found] =>
    if equal : found = index then isTrue (congrArg (fun value => [value]) equal)
    else isFalse (fun impossible => equal (Option.some.inj (congrArg List.head? impossible)))
  | [] => isFalse (fun impossible => by cases impossible)
  | _ :: _ :: _ => isFalse (fun impossible => by cases impossible)

/-- Check a finite sequence of reciprocal advances through the original retained occurrences. -/
private def follow (seed : Fin bank.rows.length) (table : List bank.Endpoints) :
    Nat → List (Fin bank.rows.length) → Fin bank.rows.length → bank.Discovery seed table
  | 0, visited, index => .exhausted visited.reverse index
  | fuel + 1, visited, index =>
    letI : Decidable (index ∈ visited) := @Membership.decideEq _ (instDecidableEqFin _) index visited
    let reached := visited.reverse
    if repeated : index ∈ visited then
      if initial : index = seed then .checked reached (bank.checkOrder reached) rfl
      else .repeated reached index ((Reverse.mem_reverse visited).mpr repeated) initial
    else
      let row := bank.rows.get index
      if ready : row.Ready then
        let piece := row.piece ready
        if outer : ContactWord.OnOuter root piece then .outer reached index ready outer
        else if placed : ContactWord.Placed piece then
          let key := ContactWord.finish piece
          match recorded : bank.matchingEntries table key with
          | [] => .unmatched reached index ready recorded
          | [next] =>
            let exits := bank.matchingExits table key
            letI : Decidable (exits = [index]) := checkReturned index exits
            if reciprocal : exits = [index] then follow seed table fuel (index :: visited) next
            else .nonReciprocal reached index next ready recorded reciprocal
          | first :: second :: tail =>
            .ambiguous reached index ready (first :: second :: tail) recorded.symm
              (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))
        else .corner reached index ready placed
      else .localUnresolved reached index ready

/-- Discover a closed mixed contour from one original seed, keeping the exact returned occurrence word.

Only matching literal finite endpoint keys are used. Each step requires
a unique forward and reverse incidence and the full word is then
checked against the original ordered-path certificate.
-/
public def discover (seed : Fin bank.rows.length) :
    Σ table : List bank.Endpoints, bank.Discovery seed table :=
  let table := bank.endpoints
  ⟨table, bank.follow seed table (bank.rows.length + 1) [] seed⟩

namespace Discovery

variable {bank} {seed : Fin bank.rows.length} {table : List bank.Endpoints}

/-- The original ordered occurrences when the retained result certifies a closed word. -/
@[expose] public def closedWord? (observed : bank.Discovery seed table) :
    Option (List (Fin bank.rows.length) × ContactWord model source depth) := by
  cases observed
  case checked order result readback =>
    clear readback
    cases result
    case checked admitted word original closure =>
      clear original admitted
      cases closure
      case closed => exact some (order, word)
      all_goals exact none
    all_goals exact none
  all_goals exact none

/-- Read whether the original finite walk stopped at a bracket that could still meet a corner. -/
public def stoppedAtCorner (observed : bank.Discovery seed table) : Bool := by
  cases observed
  case corner => exact true
  all_goals exact false

/-- Recover the original directed path and placement from the same successful discovery. -/
private theorem closedWord_evidence (observed : bank.Discovery seed table)
    {order : List (Fin bank.rows.length)} {word : ContactWord model source depth}
    (closed : observed.closedWord? = some (order, word)) :
    ∃ anchor, (∀ index : Fin word.length, ContactWord.Placed (word.get index)) ∧
      PathEndpoints ContactWord.start ContactWord.finish word anchor anchor := by
  cases observed
  case checked indices result recorded =>
    cases result
    case checked admitted originalWord originalRows closure =>
      cases closure
      case closed anchor nonempty interior placed path =>
        have same : originalWord = word := congrArg Prod.snd (Option.some.inj closed)
        have placements : ∀ index : Fin word.length, ContactWord.Placed (word.get index) := same ▸ placed
        exact ⟨anchor, placements, same ▸ path⟩
      all_goals cases closed
    all_goals cases closed
  all_goals cases closed

/-- A successful discovery reuses the exact path retained for the same directed original occurrences. -/
public theorem closedWord_path (observed : bank.Discovery seed table)
    {order : List (Fin bank.rows.length)} {word : ContactWord model source depth}
    (closed : observed.closedWord? = some (order, word)) :
    ∃ anchor, PathEndpoints ContactWord.start ContactWord.finish word anchor anchor := by
  obtain ⟨anchor, _, path⟩ := observed.closedWord_evidence closed
  exact ⟨anchor, path⟩

/-- Every occurrence of the retained closed discovery keeps its original two strict port placements. -/
public theorem closedWord_placed (observed : bank.Discovery seed table)
    {order : List (Fin bank.rows.length)} {word : ContactWord model source depth}
    (closed : observed.closedWord? = some (order, word)) (index : Fin word.length) :
    ContactWord.Placed (word.get index) := by
  obtain ⟨_, placed, _⟩ := observed.closedWord_evidence closed
  exact placed index

end Discovery

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.PieceBank
