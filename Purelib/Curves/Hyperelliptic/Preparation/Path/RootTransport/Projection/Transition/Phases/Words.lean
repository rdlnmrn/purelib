module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Transition.Phases
public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Transition.Triple.Dispatch
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Phase.WindowSchedule.Collar
public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Hinge.Phase.Words.Seams
import Purelib.Data.List.Map

/-! # Signed words from the original within-leg phase banks and paid class collars -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Bivariate
open Purelib.RootIsolation.Track
open Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
open PhaseOrder.WindowSchedule (ClassCollar MissingCut locateClass)
open RootHinge (WordComparison paidTripleWords appendWords)

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval}
  {bounds : data.RootBounds} {budget : RootStepBudget bounds}
  {start middle finish : Rational} {count : Nat}
  {source : budget.Family start count} {startFibre : RootFibre data start}
  {middleFibre : RootFibre data middle} {middleInside : interval.Contains middle}
  {finishFibre : RootFibre data finish} {finishInside : interval.Contains finish}
  {firstStep : RootFamilyStep budget source middleFibre middleInside}
  {nextStep : RootFamilyStep budget firstStep.target finishFibre finishInside}
  {firstChart : Projection.Selection (fun label : Fin count => startFibre.track (source.atIndex label).val)}
  {nextChart : Projection.Selection (fun label : Fin count => middleFibre.track (firstStep.target.atIndex label).val)}
  {firstCell : ProjectionCell firstStep firstChart} {nextCell : ProjectionCell nextStep nextChart}
  {change : Transition firstCell nextCell} {names : change.RootNames} {collar : change.Collar}

namespace CollarPhases

variable (phases : change.CollarPhases names collar)

/-- One selected original phase class on its exact paid child of the original cell switch. -/
public abbrev ClassWindow (index : Fin phases.classes.groups.length) :=
  ClassCollar collar (fun entry : change.Occurrence names collar => entry.1.val) phases.classes index

variable {phases} {index : Fin phases.classes.groups.length}

/-- The actual cached original class member belongs to the paid child collar. -/
private theorem classEntry_active (located : phases.ClassWindow index)
    (entry : Fin (phases.classes.groups.get index).entries.length) :
    ((phases.classes.groups.get index).entries.get entry).1.1.val ∈ located.block.indices := by
  let group := phases.classes.groups.get index
  have member : (group.entries.get entry).1 ∈ group.members :=
    Purelib.Data.List.Map.mem_map.mpr ⟨group.entries.get entry, List.get_mem group.entries entry, rfl⟩
  exact (located.classifies index member).mpr rfl

/-- Structural obstruction or original three-pair geometry localized at the same paid child. -/
public abbrev TripleOn (located : phases.ClassWindow index) :=
  let group := phases.classes.groups.get index
  let pair := fun entry : change.Occurrence names collar => entry.1.val
  Sum (PhaseOrder.Group.Triangle.Rejected (count := count) pair group)
    ((shape : PhaseOrder.Group.Triangle.Whole (count := count) pair group) ×
      (resolution : PhaseTriangle.ResolutionIn shape.triangle located.block) × resolution.located.Comparison)

/-- Inspect the literal original class and check all outside pairs in its exact child collar. -/
private def tripleOn (located : phases.ClassWindow index) : TripleOn located :=
  let group := phases.classes.groups.get index
  match PhaseOrder.Group.Triangle.inspect (count := count) (fun entry : change.Occurrence names collar =>
      entry.1.val) group with
  | .inl unsupported => .inl unsupported
  | .inr shape =>
    let resolution := PhaseTriangle.resolveIn shape.triangle located.block (classEntry_active located)
    .inr ⟨shape, resolution, resolution.located.compare⟩

set_option genInjectivity false in
/-- The actual signed normalization or signed obstruction at the exact selected child collar. -/
public inductive ClassAction (located : phases.ClassWindow index) where
  /-- The exact indexed original crossing yields one signed adjacent exchange. -/
  | single
      (only : located.block.indices = [(phases.classes.groups.get index).representative.1.val])
      (exchange : located.block.SingletonExchange (phases.classes.groups.get index).representative.1.val)
      (same : exchange.crossing = (phases.classes.groups.get index).representative.2.1)
      (ranked : exchange.Ranked) : ClassAction located
  /-- The retained simultaneous class preserves its shape and outside-order result. -/
  | simultaneous (result : TripleOn located) : ClassAction located

/-- Read the selected original phase rows without recomputing either the sort or any chart. -/
public def ClassAction.build (located : phases.ClassWindow index) : ClassAction located := by
  let group := phases.classes.groups.get index
  let representative := group.representative
  let pair := representative.1.val
  have present := (located.classifies index group.present).mpr rfl
  match found : located.block.indices with
  | [] => exact False.elim (List.not_mem_nil (Eq.mp (congrArg (fun values => pair ∈ values) found) present))
  | [sole] =>
    have soleMem : pair ∈ [sole] := Eq.mp (congrArg (fun values => pair ∈ values) found) present
    have original := Purelib.Data.List.Membership.mem_singleton.mp soleMem
    have only : located.block.indices = [pair] := found.trans (congrArg (fun value => [value]) original.symm)
    let exchange := located.block.singletonExchange change.orders representative.2.1 only
    exact .single only exchange (located.block.singletonExchange_crossing change.orders representative.2.1 only)
      (exchange.ranked change.orders)
  | _ :: _ :: _ => exact .simultaneous (tripleOn located)

/-- The original word comparison for this class when its exact local geometry has been paid. -/
public def ClassAction.words? {located : phases.ClassWindow index} (action : ClassAction located) :
    Option (WordComparison count) :=
  match action with
  | .single _ _ _ ranked => some ⟨ranked.word, ⟨ranked.word, .refl _⟩⟩
  | .simultaneous outcome =>
    Sum.elim (fun _ => none) (fun ready => paidTripleWords ready.2.1.located ready.2.2) outcome

variable (phases)

/-- The precise unpaid seam or a paid local comparison at this original class position. -/
public abbrev ClassResult (index : Fin phases.classes.groups.length) :=
  MissingCut phases.schedule index ⊕ ((located : phases.ClassWindow index) × ClassAction located)

/-- Read the exact saved cuts and compare a single original class on them. -/
public def classResult (index : Fin phases.classes.groups.length) : phases.ClassResult index :=
  match locateClass (fun item => item.2.1.property) (fun item => item.1.property)
      (fun item stage => item.2.2.window stage) phases.schedule index with
  | .inr blocked => .inl blocked
  | .inl located => .inr ⟨located, ClassAction.build located⟩

/-- Carry every original class comparison at its exact sorted index. -/
public def wordClasses : DependentVector fun index => phases.ClassResult index :=
  DependentVector.ofFn phases.classResult

/-- Read the paid class comparisons in the exact retained phase order. -/
public def words? (bank : DependentVector fun index => phases.ClassResult index) : Option (WordComparison count) :=
  appendWords (List.ofFn fun index => (bank.get index).elim (fun _ => none) (fun result => result.2.words?))

end CollarPhases

namespace Phases

variable (phases : change.Phases)

set_option genInjectivity false in
/-- Keep all original collars and all exact attempted class comparisons at this original switch. -/
public structure Words where
  /-- The complete original ordered collar list with its retained class outcomes. -/
  collars : List ((entry : (collar : change.Collar) × change.CollarPhases phases.names collar) ×
    DependentVector fun index => entry.2.ClassResult index)
  /-- The original collar data remain available at the same occurrence indices. -/
  collars_eq : collars.map Sigma.fst = phases.collars

/-- Attach the exact class results without computing another phase bank or event table. -/
public def prepareWords : Words phases := by
  let build (entry : (collar : change.Collar) × change.CollarPhases phases.names collar) :
      (kept : (collar : change.Collar) × change.CollarPhases phases.names collar) ×
        DependentVector fun index => kept.2.ClassResult index :=
    ⟨entry, entry.2.wordClasses⟩
  refine ⟨phases.collars.map build, ?_⟩
  rw [Purelib.Data.List.Map.map_map]
  exact Purelib.Data.List.Map.map_id _

/-- Compose every paid collar in the exact original order of the within-leg switch. -/
public def Words.comparison? {phases : change.Phases} (words : Words phases) : Option (WordComparison count) :=
  appendWords (words.collars.map (fun entry => entry.1.2.words? entry.2))

end Phases

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootFamilyStep.ProjectionCell.Transition
