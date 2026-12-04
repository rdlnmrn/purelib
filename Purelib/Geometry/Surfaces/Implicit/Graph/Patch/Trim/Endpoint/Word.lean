module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Endpoint
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Fin.Check.Unique

/-! # Checked directed words of original implicit graph trim arcs -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim

open Purelib.Data.Fin (Check)
open Purelib.Data.Fin.Check (Reciprocal Unique)
open Purelib.Data.Rat
open Fraction (Rational)
open Interval (Bounds)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3}

namespace ChartArc

variable {box : Box} {normal : Fin 3}

set_option genInjectivity false in
/-- The original two endpoint brackets come from one admitted local trim arc. -/
public inductive Source (patch : Patch equation box normal) (trim : Sparse Rational 3) where
  /-- The original arc crosses opposite faces of its checked trim cell. -/
  | opposite {axis : Fin 3} {heights : Bool → Bounds} {tests : TrimCell.Tests patch trim axis heights}
      {crossing : TrimCell.Crossing tests} (arc : crossing.Arc)
  /-- Two original adjacent wall crossings with the checked original entering and leaving directions. -/
  | adjacent {slopes : Boundary.Slopes patch trim} {observed : Boundary.Observation slopes}
      {saved : Boundary.Adjacent observed} {firstSpan lastSpan : Bounds}
      {first : (slopes.slice true saved.first.upper).TransverseBracket firstSpan}
      {last : (slopes.slice false saved.last.upper).TransverseBracket lastSpan}
      (arc : saved.Directed first last)

end ChartArc

set_option genInjectivity false in
/-- A finite arc bank retains the exact graph and original local trim geometry of each occurrence. -/
public structure ChartArc (equation trim : Sparse Rational 3) where
  /-- The exact parent chart box. -/
  box : Box
  /-- The exact parent height coordinate. -/
  normal : Fin 3
  /-- The original implicit graph chart. -/
  patch : Patch equation box normal
  /-- Its original bounded, oriented local trim geometry. -/
  source : ChartArc.Source patch trim

namespace ChartArc

variable {box : Box} {normal axis : Fin 3} {patch : Patch equation box normal} {heights : Bool → Bounds}
variable {tests : TrimCell.Tests patch trim axis heights} {crossing : TrimCell.Crossing tests}

/-- Pack the same original opposing-face arc and both of its local endpoint certificates. -/
public def ofCrossing (arc : crossing.Arc) : ChartArc equation trim :=
  ⟨box, normal, patch, .opposite arc⟩

/-- Pack the admitted adjacent faces with the same two original crossing brackets. -/
public def ofAdjacent {slopes : Boundary.Slopes patch trim} {observed : Boundary.Observation slopes}
    {saved : Boundary.Adjacent observed} {firstSpan lastSpan : Bounds}
    {first : (slopes.slice true saved.first.upper).TransverseBracket firstSpan}
    {last : (slopes.slice false saved.last.upper).TransverseBracket lastSpan}
    (arc : saved.Directed first last) : ChartArc equation trim :=
  ⟨box, normal, patch, .adjacent arc⟩

/-- The selected original opposite-face endpoint uses its exact retained two-equation observations. -/
private def oppositeEndpoint (arc : crossing.Arc) (upper : Bool) : FaceEndpoint patch trim :=
  let observations := arc.ports upper
  ⟨crossing.clockAxis, upper, crossing.faceFiber upper, crossing.faceSlice upper,
    crossing.clockAxis_ne_normal, crossing.clockAxis_ne_trim, crossing.faceFiber_clock upper,
    observations.1, observations.2⟩

/-- Read the arriving original face of the oriented chart arc. -/
public def entry (arc : ChartArc equation trim) : FaceEndpoint arc.patch trim :=
  match arc.source with
  | .opposite (crossing := original) saved => oppositeEndpoint saved original.entryUpper
  | .adjacent saved => saved.entry

/-- Read the departing original face of the oriented chart arc. -/
public def exit (arc : ChartArc equation trim) : FaceEndpoint arc.patch trim :=
  match arc.source with
  | .opposite (crossing := original) saved => oppositeEndpoint saved original.exitUpper
  | .adjacent saved => saved.exit

end ChartArc

namespace FaceEndpoint.JoinOutcome

variable {box nextBox : Box} {normal nextNormal : Fin 3}
variable {patch : Patch equation box normal} {nextPatch : Patch equation nextBox nextNormal}
variable {exit : FaceEndpoint patch trim} {entry : FaceEndpoint nextPatch trim}

/-- Only an admitted original join exposes a common finite enclosure. -/
public def available? : exit.JoinOutcome entry → Option (exit.Join entry)
  | .joined saved => some saved
  | .differentKey _ | .sameSide _ | .differentNormals _ | .differentTrimAxes _ | .differentFace _ _ |
      .unresolved _ _ => none

end FaceEndpoint.JoinOutcome

namespace ChartArc

/-- The chart bank stores both original indexed endpoint owners at every attempted incidence. -/
public abbrev FaceAttempts {count : Nat} (bank : Fin count → ChartArc equation trim) :=
  DependentVector fun before : Fin count => DependentVector fun after : Fin count =>
    (bank before).exit.JoinOutcome (bank after).entry

/-- Cache the exact finite original-face comparisons before searching for unique mates. -/
public def inspectFaces {count : Nat} (bank : Fin count → ChartArc equation trim) : FaceAttempts bank :=
  DependentVector.ofFn fun before : Fin count =>
    DependentVector.ofFn fun after : Fin count => FaceEndpoint.checkJoin (bank before).exit (bank after).entry

variable {count : Nat} {bank : Fin count → ChartArc equation trim} (attempts : FaceAttempts bank)

/-- A pair is feasible exactly when that actual cached original comparison has a common enclosure. -/
@[expose] public def Feasible (before after : Fin count) : Prop :=
  (((attempts.get before).get after).available?).isSome = true

/-- A chart exit retains its unique reciprocal entry, or its original absent or ambiguous incidence. -/
public def checkMate (before : Fin count) : Reciprocal (Feasible attempts) before :=
  Reciprocal.resolve before
    (@Unique.inspect _ (Feasible attempts before) (fun after => by unfold Feasible; infer_instance))
    (fun after => @Unique.inspect _ (fun source => Feasible attempts source after)
      (fun source => by unfold Feasible; infer_instance))

/-- Read the same checked original common enclosure from the saved pair, using its admission proof. -/
public def readJoin (before after : Fin count) (holds : Feasible attempts before after) :
    (bank before).exit.Join (bank after).entry :=
  (((attempts.get before).get after).available?).get holds

/-- Read back the exact selected certificate from its retained attempt. -/
public theorem readJoin_eq (before after : Fin count) (holds : Feasible attempts before after) :
    ((attempts.get before).get after).available? = some (readJoin attempts before after holds) :=
  (Option.some_get holds).symm

variable {links : Nat} (bank : Fin count → ChartArc equation trim)
variable (order : Fin (links + 1) → Fin count)

/-- Original adjacent positions keep their precise directed side owners through the join attempt. -/
public abbrev Attempts := DependentVector fun index : Fin links =>
  (bank (order index.castSucc)).exit.JoinOutcome (bank (order index.succ)).entry

/-- The retained original dyadic observations need no further refinement to check their specified adjacency. -/
public def inspectWord : Attempts bank order :=
  DependentVector.ofFn fun index : Fin links =>
    FaceEndpoint.checkJoin (bank (order index.castSucc)).exit (bank (order index.succ)).entry

/-- The checked directed word retains the exact set of selected adjacent joins in its prescribed order. -/
public abbrev Joins := DependentVector fun index : Fin links =>
  (bank (order index.castSucc)).exit.Join (bank (order index.succ)).entry

set_option genInjectivity false in
/-- A checked original chart word keeps every attempted pair and reports the first unresolved adjacency. -/
public inductive WordOutcome
  /-- The original word used some directed chart occurrence more than once. -/
  | repeated (invalid : ¬ (List.ofFn order).Nodup)
  /-- The actual pair of original endpoints at this position remains unresolved. -/
  | unresolved (attempts : Attempts bank order) (index : Fin links)
      (failed : ¬ ((attempts.get index).available?).isSome = true)
  /-- Every original directed neighbor has its exact same-face join at the supplied finite resolution. -/
  | ready (distinct : (List.ofFn order).Nodup) (attempts : Attempts bank order) (joins : Joins bank order)
      (readback : ∀ index, (attempts.get index).available? = some (joins.get index))

/-- Check the distinct original word and consume its exact adjacent attempts once. -/
private def checkWordUsing (load : Unit → Attempts bank order) : WordOutcome bank order := by
  if distinct : (List.ofFn order).Nodup then
    let attempts := load ()
    let options := DependentVector.ofFn fun index : Fin links => (attempts.get index).available?
    match Check.check (fun index : Fin links => (options.get index).isSome = true) with
    | .invalid index failed =>
      refine .unresolved attempts index ?_
      intro paid
      exact failed ((congrArg Option.isSome (DependentVector.ofFn_get
        (fun slot : Fin links => (attempts.get slot).available?) index)).trans paid)
    | .valid all =>
      let chosen := fun index : Fin links => (options.get index).get (all index)
      let joins := DependentVector.ofFn chosen
      refine .ready distinct attempts joins (fun index => ?_)
      have original := DependentVector.ofFn_get (fun slot : Fin links => (attempts.get slot).available?) index
      rw [DependentVector.ofFn_get chosen]
      exact original.symm.trans (Option.some_get (all index)).symm
  else exact .repeated distinct

/-- Certify the selected finite word directly from its retained directed endpoints. -/
public def checkWord : WordOutcome bank order :=
  checkWordUsing bank order (fun _ => inspectWord bank order)

/-- Certify the selected original word using existing bank comparisons without rechecking the same pair. -/
public def checkWordFromFaces (saved : FaceAttempts bank) : WordOutcome bank order :=
  checkWordUsing bank order (fun _ => DependentVector.ofFn fun position : Fin links =>
    (saved.get (order position.castSucc)).get (order position.succ))

end ChartArc

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim
