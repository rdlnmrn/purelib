module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Crossing
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Differential

/-! # Boundary faces of an ambient trim on an implicit chart -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}
variable {patch : Patch equation box normal}

/-- The original transverse fiber traces the requested wall in the chart's cyclic axis order. -/
@[expose] public def edge (box : Box) (normal : Fin 3) (first upper : Bool) : Fiber box where
  direction := clockAxis normal first
  base := fun coordinate => box.endpoint coordinate upper
  base_inside := fun coordinate _ => box.endpoint_contains coordinate upper

set_option genInjectivity false in
/-- Original trim secants with strict slope tests in both planar directions of the same chart. -/
public structure Slopes (patch : Patch equation box normal) (trim : Sparse Rational 3) where
  /-- The same ambient trim secants are used on all four original walls. -/
  secants : SecantRanges trim box
  /-- The strict corrected slope along the first transverse coordinate. -/
  first : StrictSign (patch.trimSlopeRange secants (clockAxis normal true))
  /-- The strict corrected slope along the other transverse coordinate. -/
  last : StrictSign (patch.trimSlopeRange secants (clockAxis normal false))

/-- A wall uses the selected original coordinate bracket and the checked slope in that direction. -/
public def Slopes.slice (saved : Slopes patch trim) (first upper : Bool) :
    Slice patch trim (edge box normal first upper) :=
  ⟨clockAxis_ne_normal normal first, saved.secants,
    match first with
    | false => saved.last
    | true => saved.first⟩

/-- The slice's joint level points are exactly the originals on the corresponding wall. -/
public theorem Slopes.slice_joint_iff (saved : Slopes patch trim) (first upper : Bool)
    (point : Fin 3 → Rational) :
    (saved.slice first upper).JointRoot point ↔
      box.Contains point ∧ equation.eval point = 0 ∧ trim.eval point = 0 ∧
        point (solvingAxis normal first) = box.endpoint (solvingAxis normal first) upper := by
  have notClock : solvingAxis normal first ≠ clockAxis normal first := by
    cases first
    · exact (graphAxes_distinct normal).1
    · exact Ne.symm (graphAxes_distinct normal).1
  have notNormal : solvingAxis normal first ≠ normal := clockAxis_ne_normal normal (!first)
  constructor
  · intro joint
    exact ⟨joint.1, joint.2.1, joint.2.2.1, joint.2.2.2 _ notClock notNormal⟩
  · intro ⟨inside, zero, level, fixed⟩
    refine ⟨inside, zero, level, ?_⟩
    intro coordinate offClock offHeight
    have isWall : coordinate = solvingAxis normal first := by
      rcases graphAxes_complete normal coordinate with t | r | n
      · cases first
        · exact t
        · exact (offClock t).elim
      · cases first
        · exact (offClock r).elim
        · exact r
      · exact (offHeight n).elim
    exact isWall.symm ▸ fixed

set_option genInjectivity false in
/-- The actual two endpoint observations of the complete original transverse wall. -/
public structure Endpoints (saved : Slopes patch trim) (first upper : Bool) where
  /-- The original lower transverse clock and its complete height decision. -/
  lower : (saved.slice first upper).Reading (box.axis (clockAxis normal first)).lower
  /-- The original upper transverse clock and its complete height decision. -/
  higher : (saved.slice first upper).Reading (box.axis (clockAxis normal first)).upper

/-- Compute the original graph and ambient trim observations at both wall endpoints. -/
public def Endpoints.read (saved : Slopes patch trim) (first upper : Bool) (heightDepth : Nat) :
    Endpoints saved first upper :=
  let wall := saved.slice first upper
  let span := box.axis (clockAxis normal first)
  ⟨wall.read span.lower ⟨le_rfl, span.valid⟩ heightDepth,
    wall.read span.upper ⟨span.valid, le_rfl⟩ heightDepth⟩

variable {slopes : Slopes patch trim} {first upper : Bool}

set_option genInjectivity false in
/-- Classify a whole original wall from the retained pair of original corner observations. -/
public inductive Wall (saved : Endpoints slopes first upper) where
  /-- The increasing oriented trim is already positive at the lower wall endpoint. -/
  | above (positive : 0 < saved.lower.corrected.lower)
  /-- The increasing oriented trim is still negative at the upper wall endpoint. -/
  | below (negative : saved.higher.corrected.upper < 0)
  /-- Both original corner observations bracket the joint crossing. -/
  | crossing (negative : saved.lower.corrected.upper < 0) (positive : 0 < saved.higher.corrected.lower)
  /-- The finite graph enclosures leave at least one corner sign unresolved. -/
  | unresolved (lowerPossible : ¬ 0 < saved.lower.corrected.lower)
      (upperPossible : ¬ saved.higher.corrected.upper < 0)
      (unpaid : ¬ (saved.lower.corrected.upper < 0 ∧ 0 < saved.higher.corrected.lower))

/-- Check each original wall using its two already materialized endpoint ranges. -/
public def Endpoints.classify (saved : Endpoints slopes first upper) : Wall saved :=
  if positive : 0 < saved.lower.corrected.lower then .above positive
  else if negative : saved.higher.corrected.upper < 0 then .below negative
  else if crossed : saved.lower.corrected.upper < 0 ∧ 0 < saved.higher.corrected.lower then
    .crossing crossed.1 crossed.2
  else .unresolved positive negative crossed

namespace Wall

/-- The retained result certifies that the original wall is disjoint from the joint level. -/
@[expose] public def Clear {saved : Endpoints slopes first upper} : Wall saved → Prop
  | .above _ | .below _ => True
  | .crossing .. | .unresolved .. => False

/-- The retained result certifies opposing original signs on the whole wall. -/
@[expose] public def Crosses {saved : Endpoints slopes first upper} : Wall saved → Prop
  | .crossing .. => True
  | .above _ | .below _ | .unresolved .. => False

/-- Use the original wall observation to decide whether it is clear. -/
public instance {saved : Endpoints slopes first upper} (wall : Wall saved) : Decidable wall.Clear := by
  cases wall <;> first | exact .isTrue True.intro | exact .isFalse (fun impossible => impossible)

/-- Use the original wall observation to decide whether it certifies a crossing. -/
public instance {saved : Endpoints slopes first upper} (wall : Wall saved) : Decidable wall.Crosses := by
  cases wall <;> first | exact .isTrue True.intro | exact .isFalse (fun impossible => impossible)

/-- Every clear wall excludes a common original level point, including at either actual corner. -/
public theorem excludes {saved : Endpoints slopes first upper} (wall : Wall saved) (disjoint : wall.Clear)
    {point : Fin 3 → Rational} (joint : (slopes.slice first upper).JointRoot point) : False := by
  cases wall with
  | above positive => exact (saved.lower.root_before_strict joint positive).2 (joint.1 _).1
  | below negative => exact (saved.higher.root_after_strict joint negative).2 (joint.1 _).2
  | crossing _ _ => exact disjoint
  | unresolved _ _ _ => exact disjoint

/-- Read the checked transverse bracket with both original corner observations intact. -/
public def bracket {saved : Endpoints slopes first upper} (wall : Wall saved) (crosses : wall.Crosses) :
    (slopes.slice first upper).TransverseBracket (box.axis (clockAxis normal first)) :=
  match wall with
  | .crossing negative positive => ⟨saved.lower, negative, saved.higher, positive⟩
  | .above _ | .below _ | .unresolved .. => crosses.elim

end Wall

set_option genInjectivity false in
/-- The finite bank checks each of the four original walls with the same chart, trim and secant bank. -/
public structure Observation (slopes : Slopes patch trim) where
  /-- The supplied height depth for each original cached endpoint. -/
  heightDepth : Nat
  /-- The two original corner reads for each of the four physical walls. -/
  read (first upper : Bool) : Endpoints slopes first upper
  /-- The exact classifications of the retained corner reads. -/
  wall (first upper : Bool) : Wall (read first upper)
  /-- Each corner read is the original bounded observation on that exact wall. -/
  read_eq (first upper : Bool) : read first upper = Endpoints.read slopes first upper heightDepth
  /-- Each wall classification comes from its exact retained corner reads. -/
  wall_eq (first upper : Bool) : wall first upper = (read first upper).classify

/-- Read and classify the original bank, sharing each wall's corner reads with its own checker. -/
public def observe (slopes : Slopes patch trim) (heightDepth : Nat) : Observation slopes :=
  let evidence := fun first upper =>
    let corners := Endpoints.read slopes first upper heightDepth
    (⟨corners, corners.classify⟩ : (read : Endpoints slopes first upper) × Wall read)
  let firstLower := evidence true false
  let firstUpper := evidence true true
  let lastLower := evidence false false
  let lastUpper := evidence false true
  let bank (first upper : Bool) : (read : Endpoints slopes first upper) × Wall read :=
    match first, upper with
    | true, false => firstLower
    | true, true => firstUpper
    | false, false => lastLower
    | false, true => lastUpper
  ⟨heightDepth, fun first upper => (bank first upper).1, fun first upper => (bank first upper).2,
    fun first upper => by cases first <;> cases upper <;> rfl,
    fun first upper => by cases first <;> cases upper <;> rfl⟩

set_option genInjectivity false in
/-- A boundary attempt keeps both original slope decisions and any admitted wall observations. -/
public inductive Attempt (patch : Patch equation box normal) (secants : SecantRanges trim box) where
  /-- The first slope still allows zero, and the second original decision is retained. -/
  | firstUnresolved (possible : (patch.trimSlopeRange secants (clockAxis normal true)).Contains 0)
      (last : StrictSign.Check (patch.trimSlopeRange secants (clockAxis normal false)))
  /-- The first slope is strict, but the other slope enclosure still allows zero. -/
  | lastUnresolved (first : StrictSign (patch.trimSlopeRange secants (clockAxis normal true)))
      (possible : (patch.trimSlopeRange secants (clockAxis normal false)).Contains 0)
  /-- Both strict slopes and all four original wall observations are retained. -/
  | observed (slopes : Slopes patch trim) (original : slopes.secants = secants) (walls : Observation slopes)

/-- Compute both original trim margins before reading the actual wall brackets. -/
public def inspect (patch : Patch equation box normal) (trim : Sparse Rational 3) (heightDepth : Nat) :
    (secants : SecantRanges trim box) × Attempt patch secants :=
  let secants := SecantRanges.ofEquation trim box
  ⟨secants, match StrictSign.check (patch.trimSlopeRange secants (clockAxis normal true)),
      StrictSign.check (patch.trimSlopeRange secants (clockAxis normal false)) with
    | .possible possible, last => .firstUnresolved possible last
    | .signed first, .possible possible => .lastUnresolved first possible
    | .signed first, .signed last =>
      let slopes := ⟨secants, first, last⟩
      .observed slopes rfl (observe slopes heightDepth)⟩

variable {slopes : Slopes patch trim}

set_option genInjectivity false in
/-- Exactly one of the two walls parallel to the selected coordinate has a checked crossing. -/
public structure WallChoice (observed : Observation slopes) (first : Bool) where
  /-- The original selected side transverse to this wall's clock direction. -/
  upper : Bool
  /-- The selected original wall has a joint crossing bracket. -/
  crosses : (observed.wall first upper).Crosses
  /-- The opposite original wall is disjoint from the joint level. -/
  opposite : (observed.wall first (!upper)).Clear

set_option genInjectivity false in
/-- Check a pair of parallel walls while retaining any failed original sign conditions. -/
public inductive WallSelection (observed : Observation slopes) (first : Bool) where
  /-- One original wall crosses and its checked opposite is clear. -/
  | selected (choice : WallChoice observed first)
  /-- The retained outcomes pay neither arrangement of a crossing with a clear opposite. -/
  | unresolved
      (lower : ¬ (observed.wall first false).Crosses ∨ ¬ (observed.wall first true).Clear)
      (higher : ¬ (observed.wall first true).Crosses ∨ ¬ (observed.wall first false).Clear)

/-- Select a crossing wall only when the opposite one has a certified exclusion. -/
public def Observation.select (observed : Observation slopes) (first : Bool) : WallSelection observed first :=
  if lower : (observed.wall first false).Crosses ∧ (observed.wall first true).Clear then
    .selected ⟨false, lower.1, lower.2⟩
  else if higher : (observed.wall first true).Crosses ∧ (observed.wall first false).Clear then
    .selected ⟨true, higher.1, higher.2⟩
  else
    .unresolved
      (if lowerCross : (observed.wall first false).Crosses then .inr (fun clear => lower ⟨lowerCross, clear⟩)
       else .inl lowerCross)
      (if upperCross : (observed.wall first true).Crosses then .inr (fun clear => higher ⟨upperCross, clear⟩)
       else .inl upperCross)

/-- Read the original crossing bracket chosen by the two checked parallel wall observations. -/
public def WallChoice.bracket {observed : Observation slopes} {first : Bool}
    (saved : WallChoice observed first) :
    (slopes.slice first saved.upper).TransverseBracket (box.axis (clockAxis normal first)) :=
  (observed.wall first saved.upper).bracket saved.crosses

/-- A joint level point on one of the two original parallel walls is covered by the chosen crossing. -/
public theorem WallChoice.covers {observed : Observation slopes} {first : Bool}
    (saved : WallChoice observed first) (upper : Bool) {point : Fin 3 → Rational}
    (joint : (slopes.slice first upper).JointRoot point) :
    upper = saved.upper ∧ (box.axis (clockAxis normal first)).Contains (point (clockAxis normal first)) := by
  have original : upper = saved.upper := by
    by_cases same : upper = saved.upper
    · exact same
    · have other : upper = !saved.upper := by
        generalize read : saved.upper = picked at same ⊢
        cases upper <;> cases picked
        · exact (same rfl).elim
        · rfl
        · rfl
        · exact (same rfl).elim
      subst upper
      exact ((observed.wall first (!saved.upper)).excludes saved.opposite joint).elim
  subst upper
  exact ⟨rfl, saved.bracket.covers joint⟩

set_option genInjectivity false in
/-- The joint level crosses two adjacent original walls, with checked exclusions on the other two.

The original brackets retain both equations at both ends. At a certified
crossing, the two chosen faces have different fixed coordinate axes.
-/
public structure Adjacent (observed : Observation slopes) where
  /-- The crossing of the wall parallel to the first chart coordinate. -/
  first : WallChoice observed true
  /-- The crossing of the wall parallel to the second chart coordinate. -/
  last : WallChoice observed false

set_option genInjectivity false in
/-- The adjacent-wall check retains both original directional selections on an inconclusive attempt. -/
public inductive AdjacentOutcome (observed : Observation slopes) where
  /-- The original joint level is bracketed on the two chosen adjacent walls. -/
  | crossed (saved : Adjacent observed)
  /-- The observed outcome comes from the actual two directed checks. -/
  | unresolvedFirst
      (lower : ¬ (observed.wall true false).Crosses ∨ ¬ (observed.wall true true).Clear)
      (higher : ¬ (observed.wall true true).Crosses ∨ ¬ (observed.wall true false).Clear)
      (last : WallSelection observed false)
  /-- The first wall pair certifies a crossing but the second pair remains unresolved. -/
  | unresolvedLast (first : WallChoice observed true)
      (lower : ¬ (observed.wall false false).Crosses ∨ ¬ (observed.wall false true).Clear)
      (higher : ¬ (observed.wall false true).Crosses ∨ ¬ (observed.wall false false).Clear)

/-- Certify a corner crossing directly from the actual four original wall results. -/
public def Observation.inspectAdjacent (observed : Observation slopes) : AdjacentOutcome observed :=
  match observed.select true, observed.select false with
  | .selected first, .selected last => .crossed ⟨first, last⟩
  | .unresolved lower higher, last => .unresolvedFirst lower higher last
  | .selected first, .unresolved lower higher => .unresolvedLast first lower higher

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary
