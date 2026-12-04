module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Clock
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Crossing.Turning
public import Purelib.Integration.Partition.Interval.Dyadic
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Signed quadrature at the original joint implicit trim crossings -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary

open Purelib.Data.Rat
open Fraction (Rational)
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}
variable {patch : Patch equation box normal} {slopes : Slopes patch trim}

/-- The original transverse fiber fixes the selected boundary clock at the supplied tag. -/
public def clockFiber (firstClock : Bool) (time : Rational)
    (inside : (box.axis (clockAxis normal firstClock)).Contains time) : Fiber box where
  direction := solvingAxis normal firstClock
  base := fun axis => if axis = clockAxis normal firstClock then time else (box.axis axis).lower
  base_inside := by
    intro axis _
    by_cases equal : axis = clockAxis normal firstClock
    · rw [ite_eq_left equal, equal]
      exact inside
    · rw [ite_eq_right equal]
      exact ⟨Fraction.Order.Basic.le_refl _, (box.axis axis).valid⟩

/-- The tag's fiber varies the original complementary transverse coordinate. -/
public theorem clockFiber_direction (firstClock : Bool) (time : Rational)
    (inside : (box.axis (clockAxis normal firstClock)).Contains time) :
    (clockFiber firstClock time inside).direction = solvingAxis normal firstClock := (rfl)

/-- Reading the original fixed axis gives the exact input clock tag. -/
public theorem clockFiber_base (firstClock : Bool) (time : Rational)
    (inside : (box.axis (clockAxis normal firstClock)).Contains time) :
    (clockFiber firstClock time inside).base (clockAxis normal firstClock) = time := by
  unfold clockFiber
  dsimp only
  exact ite_eq_left rfl

set_option genInjectivity false in
/-- The one original strict solve direction shared by all tags of a clocked trim reading.

The clock's complement is the solved coordinate. The retained secants
and its strict sign suffice for every original tag slice, including when
the derivative along the clock changes sign.
-/
public structure SolveDirection (patch : Patch equation box normal) (trim : Sparse Rational 3)
    (firstClock : Bool) where
  /-- The same original ambient trim secants at every clock tag. -/
  secants : SecantRanges trim box
  /-- The one signed corrected slope used by the original transverse solve. -/
  signed : StrictSign (patch.trimSlopeRange secants (solvingAxis normal firstClock))

/-- Select the original solve sign from an adjacent arc's two checked wall directions. -/
public def Slopes.forClock (saved : Slopes patch trim) (firstClock : Bool) : SolveDirection patch trim firstClock :=
  ⟨saved.secants, match firstClock with
    | false => saved.first
    | true => saved.last⟩

/-- Use the retained corrected slope to construct the original slice at the clock tag. -/
public def SolveDirection.clockSlice {firstClock : Bool} (saved : SolveDirection patch trim firstClock)
    (time : Rational) (inside : (box.axis (clockAxis normal firstClock)).Contains time) :
    Slice patch trim (clockFiber firstClock time inside) :=
  ⟨clockAxis_ne_normal normal (!firstClock), saved.secants, saved.signed⟩

/-- Every original tag uses the same retained ambient trim secants. -/
public theorem SolveDirection.clockSlice_ranges {firstClock : Bool} (saved : SolveDirection patch trim firstClock)
    (time : Rational) (inside : (box.axis (clockAxis normal firstClock)).Contains time) :
    (saved.clockSlice time inside).ranges = saved.secants :=
  (rfl)

/-- The orientation machinery reads the same boundary clock used to construct the slice. -/
public theorem SolveDirection.clockSlice_clock {firstClock : Bool} (saved : SolveDirection patch trim firstClock)
    (time : Rational) (inside : (box.axis (clockAxis normal firstClock)).Contains time) :
    (saved.clockSlice time inside).boundaryClock = firstClock := by
  rw [Slice.boundaryClock, clockFiber_direction]
  cases firstClock
  · exact decide_eq_false (fun unequal => unequal rfl)
  · exact decide_eq_true (graphAxes_distinct normal).1.symm

/-- Every original tag traverses the boundary in the same direction from the retained solve sign. -/
public theorem SolveDirection.clockSlice_forward {firstClock : Bool} (saved : SolveDirection patch trim firstClock)
    (time : Rational) (inside : (box.axis (clockAxis normal firstClock)).Contains time) :
    (saved.clockSlice time inside).boundaryForward = Differential.boundaryForward firstClock saved.signed := by
  rw [Slice.boundaryForward_eq, saved.clockSlice_clock]
  rfl

set_option genInjectivity false in
/-- Both original polynomial jets and the three finite depths for one boundary quadrature. -/
public structure ReadingRequest (patch : Patch equation box normal) (trim : Sparse Rational 3) where
  /-- The retained ambient derivative ranges of the graph equation. -/
  graphRanges : DerivativeRanges equation box
  /-- The retained ambient derivative ranges of the trim equation. -/
  trimRanges : DerivativeRanges trim box
  /-- The checked second jet of the original graph equation. -/
  graphJet : PolynomialJet graphRanges
  /-- The checked second jet of the original trim equation. -/
  trimJet : PolynomialJet trimRanges
  /-- The same rational normalization is used at every boundary sample. -/
  period : Quadrature
  /-- Dyadic depth of the original boundary clock interval. -/
  clockDepth : Nat
  /-- Height bisection depth used for each original transverse observation. -/
  heightDepth : Nat
  /-- The number of transverse refinement steps requested at each tag. -/
  solveDepth : Nat

/-- The graph and trim jets come from their original sparse equations. -/
public def ReadingRequest.ofEquations (patch : Patch equation box normal) (trim : Sparse Rational 3)
    (period : Quadrature) (clockDepth heightDepth solveDepth : Nat) : ReadingRequest patch trim :=
  let graphRanges := DerivativeRanges.ofEquation equation box
  let trimRanges := DerivativeRanges.ofEquation trim box
  ⟨graphRanges, trimRanges, PolynomialJet.ofRanges graphRanges, PolynomialJet.ofRanges trimRanges,
    period, clockDepth, heightDepth, solveDepth⟩

/-- Building the jets from the original equations retains the supplied period grid. -/
public theorem ReadingRequest.ofEquations_period (patch : Patch equation box normal) (trim : Sparse Rational 3)
    (period : Quadrature) (clockDepth heightDepth solveDepth : Nat) :
    (ReadingRequest.ofEquations patch trim period clockDepth heightDepth solveDepth).period = period := (rfl)

set_option genInjectivity false in
/-- The signed angular and connection readings, using the same period normalization. -/
public structure TurningTerms where
  /-- The frame angular term. -/
  angular : Rational
  /-- The connection term. -/
  connection : Rational

/-- The angular and connection terms add to the signed geodesic reading. -/
@[expose] public def TurningTerms.geodesic (terms : TurningTerms) : Rational :=
  terms.angular + terms.connection

/-- Check the original solve endpoints on the exact tag slice at the requested height depth. -/
public def SolveDirection.tagEndpoints {firstClock : Bool} (saved : SolveDirection patch trim firstClock)
    (request : ReadingRequest patch trim) (solve : Bounds)
    (solveInside : solve.Refines (box.axis (solvingAxis normal firstClock)))
    (time : Rational) (inside : (box.axis (clockAxis normal firstClock)).Contains time) :
    (saved.clockSlice time inside).Endpoints solve :=
  (saved.clockSlice time inside).inspectEndpoints solve
    (clockFiber_direction firstClock time inside ▸ solveInside) request.heightDepth

variable {request : ReadingRequest patch trim} {firstClock : Bool} {solve : Bounds}
variable {direction : SolveDirection patch trim firstClock} {time : Rational}
  {inside : (box.axis (clockAxis normal firstClock)).Contains time}

set_option genInjectivity false in
/-- A successful sample retains the original sign tests, final bracket and signed turning readings.

The bracket and its two observations are indexed by the exact slice at
the original clock tag. Its lower observation supplies both ambient
jets and all three turning terms.
-/
public structure Sample (direction : SolveDirection patch trim firstClock) (request : ReadingRequest patch trim)
    (solve : Bounds) (time : Rational)
    (inside : (box.axis (clockAxis normal firstClock)).Contains time) where
  /-- The two accepted endpoint signs on the original solve interval. -/
  initial : (direction.clockSlice time inside).TransverseBracket solve
  /-- These are the exact original endpoint decisions at the requested height depth. -/
  initial_eq : ∀ solveInside, direction.tagEndpoints request solve solveInside time inside = .certified initial
  /-- The final span computed by the requested original transverse refinement. -/
  span : Bounds
  /-- The final span lies in the original solve interval. -/
  nested : span.Refines solve
  /-- The two actual endpoint observations of the final solve span. -/
  retained : (direction.clockSlice time inside).TransverseBracket span
  /-- The exact bounded refinement completed on those same original observations. -/
  refined : initial.refine request.heightDepth request.solveDepth = .finished span nested retained
  /-- The stored signed angular and connection readings at the actual lower observation. -/
  terms : TurningTerms
  /-- The angular term is computed from the joint tag's original ambient jets. -/
  angular_eq : terms.angular =
    (retained.first.differential request.graphJet request.trimJet).periodAngular request.period
      (direction.clockSlice time inside).boundaryForward
  /-- The connection term is computed from the same original ambient jets. -/
  connection_eq : terms.connection =
    (retained.first.differential request.graphJet request.trimJet).periodConnection request.period
      (direction.clockSlice time inside).boundaryForward

namespace Sample

/-- The actual retained ambient point has the original quadrature clock coordinate. -/
public theorem point_clock (sample : Sample direction request solve time inside) :
    sample.retained.first.point (clockAxis normal firstClock) = time := by
  have fixed := sample.retained.first.point_boundaryClock
  rw [direction.clockSlice_clock] at fixed
  exact fixed.trans (clockFiber_base firstClock time inside)

/-- The exact signed geodesic reading is the sum of the two cached terms. -/
public theorem geodesic_eq (sample : Sample direction request solve time inside) :
    sample.terms.geodesic =
      (sample.retained.first.differential request.graphJet request.trimJet).periodGeodesic request.period
        (direction.clockSlice time inside).boundaryForward := by
  unfold TurningTerms.geodesic
  rw [sample.angular_eq, sample.connection_eq]
  exact (sample.retained.first.periodGeodesic_eq request.graphJet request.trimJet request.period).symm

end Sample

set_option genInjectivity false in
/-- The first unresolved operation at an actual boundary tag. -/
public inductive Unresolved (direction : SolveDirection patch trim firstClock) (request : ReadingRequest patch trim)
    (solve : Bounds) (time : Rational)
    (inside : (box.axis (clockAxis normal firstClock)).Contains time) where
  /-- A lower or upper sign test was inconclusive and retains its actual observations. -/
  | endpoints (attempt : (direction.clockSlice time inside).Endpoints solve) (blocked : attempt.Blocked)
      (read : ∀ solveInside, direction.tagEndpoints request solve solveInside time inside = attempt)
  /-- Refinement stopped at its first unresolved step with the last retained bracket. -/
  | refinement (initial : (direction.clockSlice time inside).TransverseBracket solve)
      (initial_eq : ∀ solveInside,
        direction.tagEndpoints request solve solveInside time inside = .certified initial)
      (span : Bounds) (nested : span.Refines solve)
      (retained : (direction.clockSlice time inside).TransverseBracket span)
      (remaining : Nat) (positive : 0 < remaining) (available : remaining ≤ request.solveDepth)
      (step : (direction.clockSlice time inside).Step span) (blocked : step.Blocked)
      (read : initial.refine request.heightDepth request.solveDepth =
        .stopped span nested retained remaining positive available step blocked)

/-- Observe one exact checked slice, stopping at the first unresolved sign or refinement step. -/
public def inspectTag (direction : SolveDirection patch trim firstClock) (request : ReadingRequest patch trim)
    (solve : Bounds) (solveInside : solve.Refines (box.axis (solvingAxis normal firstClock)))
    (time : Rational) (inside : (box.axis (clockAxis normal firstClock)).Contains time) :
    Except (Unresolved direction request solve time inside)
      (Sample direction request solve time inside) :=
  let slice := direction.clockSlice time inside
  match observed : direction.tagEndpoints request solve solveInside time inside with
  | .lower first unpaid => .error (.endpoints (.lower first unpaid) True.intro (fun _ => observed))
  | .upper first negative last unpaid =>
    .error (.endpoints (.upper first negative last unpaid) True.intro (fun _ => observed))
  | .certified original =>
    match read : original.refine request.heightDepth request.solveDepth with
    | .finished span nested retained =>
      let motion := retained.first.differential request.graphJet request.trimJet
      let terms := ⟨motion.periodAngular request.period slice.boundaryForward,
        motion.periodConnection request.period slice.boundaryForward⟩
      .ok ⟨original, fun _ => observed, span, nested, retained, read, terms, rfl, rfl⟩
    | .stopped span nested retained remaining positive available step blocked =>
      .error (.refinement original (fun _ => observed) span nested retained remaining positive available
        step blocked read)

set_option genInjectivity false in
/-- The attempted original interval list retains the successful prefix and exact first unresolved cell.

Each row is indexed by the actual clock cell. A stopped row keeps its
original tag, attempted observations and the shared requested depths.
-/
public inductive Reading (direction : SolveDirection patch trim firstClock) (request : ReadingRequest patch trim)
    (solve : Bounds) : List ClockCell → Type where
  /-- All of the original cells have been read. -/
  | done : Reading direction request solve []
  /-- The original current cell retains its successful sample and the following attempt. -/
  | next {cell : ClockCell} {tail : List ClockCell}
      {inside : (box.axis (clockAxis normal firstClock)).Contains cell.start}
      (sample : Sample direction request solve cell.start inside)
      (rest : Reading direction request solve tail) : Reading direction request solve (cell :: tail)
  /-- The original current cell is the first sign or refinement that stopped the reading. -/
  | stopped {cell : ClockCell} {tail : List ClockCell}
      {inside : (box.axis (clockAxis normal firstClock)).Contains cell.start}
      (failure : Unresolved direction request solve cell.start inside) :
      Reading direction request solve (cell :: tail)

/-- Read the original interval list in order, using each actual lower tag once. -/
private def readCells (direction : SolveDirection patch trim firstClock) (request : ReadingRequest patch trim)
    (solve : Bounds) (solveInside : solve.Refines (box.axis (solvingAxis normal firstClock))) :
    (cells : List ClockCell) → (∀ cell ∈ cells, (box.axis (clockAxis normal firstClock)).Contains cell.start) →
      Reading direction request solve cells
  | [], _ => .done
  | cell :: tail, covered =>
    match inspectTag direction request solve solveInside cell.start (covered cell (.head _)) with
    | .ok sample => .next sample (readCells direction request solve solveInside tail
        (fun next member => covered next (.tail _ member)))
    | .error failure => .stopped failure

/-- Observe the exact dyadic partition of the retained rational clock span.

The original graph and trim equations, period normalization and strict
solve slope are shared over all tags. The sign of each term uses the
orientation induced by the original trim, even when the clock runs backwards.
-/
public def inspectReading (direction : SolveDirection patch trim firstClock) (request : ReadingRequest patch trim)
    (clock solve : Bounds) (clockInside : clock.Refines (box.axis (clockAxis normal firstClock)))
    (solveInside : solve.Refines (box.axis (solvingAxis normal firstClock))) :
    Reading direction request solve (ClockCell.dyadic clock request.clockDepth) :=
  readCells direction request solve solveInside (ClockCell.dyadic clock request.clockDepth)
    (fun _ member =>
      let covered := (ClockCell.dyadic_contained clock request.clockDepth member).1
      ⟨clockInside.1.trans covered.1, covered.2.trans clockInside.2⟩)

namespace Reading

/-- Weight each retained angular and connection term by its original interval length.

A reading stopped at any original tag has no total. Every term in a
successful total comes from a retained sample, in original interval order.
-/
public def totals : {cells : List ClockCell} → Reading direction request solve cells → Option TurningTerms
  | _, .done => some ⟨0, 0⟩
  | _, .stopped _ => none
  | _, .next (cell := cell) sample rest =>
    match totals rest with
    | none => none
    | some tail =>
      some ⟨ClockCell.taggedReading [cell] (fun _ => sample.terms.angular) + tail.angular,
        ClockCell.taggedReading [cell] (fun _ => sample.terms.connection) + tail.connection⟩

/-- A reading's empty suffix has zero angular and connection totals. -/
public theorem totals_done (direction : SolveDirection patch trim firstClock) (request : ReadingRequest patch trim)
    (solve : Bounds) :
    (Reading.done : Reading direction request solve []).totals = some ⟨0, 0⟩ :=
  (rfl)

/-- The original unresolved sample has no completed boundary total. -/
public theorem totals_stopped {cell : ClockCell} {tail : List ClockCell}
    {inside : (box.axis (clockAxis normal firstClock)).Contains cell.start}
    (failure : Unresolved direction request solve cell.start inside) :
    (Reading.stopped (tail := tail) failure).totals = none :=
  (rfl)

/-- A completed suffix adds only the original cell's weighted retained terms. -/
public theorem totals_next {cell : ClockCell} {tail : List ClockCell}
    {inside : (box.axis (clockAxis normal firstClock)).Contains cell.start}
    (sample : Sample direction request solve cell.start inside)
    (rest : Reading direction request solve tail) :
    (Reading.next sample rest).totals =
      rest.totals.map (fun total =>
        ⟨ClockCell.taggedReading [cell] (fun _ => sample.terms.angular) + total.angular,
          ClockCell.taggedReading [cell] (fun _ => sample.terms.connection) + total.connection⟩) :=
  by
    change (match rest.totals with
      | none => none
      | some total => some
        (⟨ClockCell.taggedReading [cell] (fun _ => sample.terms.angular) + total.angular,
          ClockCell.taggedReading [cell] (fun _ => sample.terms.connection) + total.connection⟩ : TurningTerms)) = _
    cases rest.totals <;> rfl

end Reading

namespace Adjacent

variable {observed : Observation slopes}

set_option genInjectivity false in
/-- A central quadrature for an actual adjacent-wall arc, retaining the unresolved terminal span.

The exact bracket on the original terminal wall is retained as an input
index. Its width is the checked clock allowance of the pending terminal.
-/
public structure CentralReading (saved : Adjacent observed) (request : ReadingRequest patch trim)
    (firstClock : Bool) {exit : Bounds}
    (original : (slopes.slice firstClock (saved.terminalWall firstClock).upper).TransverseBracket exit) where
  /-- The unresolved terminal keeps the actual original wall crossing bracket. -/
  terminal : (slopes.slice firstClock (saved.terminalWall firstClock).upper).TransverseBracket exit
  /-- The pending bracket is the exact input terminal observation. -/
  terminal_eq : terminal = original
  /-- The quadrature attempts only the original certified central clock span. -/
  central : Reading (slopes.forClock firstClock) request (box.axis (solvingAxis normal firstClock))
    (ClockCell.dyadic (saved.centralSpan firstClock terminal) request.clockDepth)

/-- Read the central span using the original whole solve interval.

The terminal trim contribution remains unresolved even when every
central tag was paid. The original terminal bracket continues to bound
the unpaid clock length.
-/
public def inspectCentral (saved : Adjacent observed) (request : ReadingRequest patch trim)
    (firstClock : Bool) {exit : Bounds}
    (terminal : (slopes.slice firstClock (saved.terminalWall firstClock).upper).TransverseBracket exit) :
    CentralReading saved request firstClock terminal :=
  ⟨terminal, rfl, inspectReading (slopes.forClock firstClock) request (saved.centralSpan firstClock terminal)
    (box.axis (solvingAxis normal firstClock)) (saved.centralSpan_refines firstClock terminal)
    ⟨Fraction.Order.Basic.le_refl _, Fraction.Order.Basic.le_refl _⟩⟩

end Adjacent

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary
