module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Hinge.Phase.Triple
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Collar.Exchange.Rank
public import Purelib.Topology.Knot.Braid.Artin
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation

/-! # Signed word normalization on the original hinge collars -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootHinge

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Polynomial.Dense.Bivariate
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Owner.Family.Basic (OwnerFamily)
open Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
open Purelib.Topology.Knot.Braid

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval}
  {bounds : data.RootBounds} {budget : RootStepBudget bounds} {count : Nat}
  {polynomial : CoefficientPolynomial} {source : OwnerFamily polynomial count}
  {start : Rational} {same : polynomial = data.polynomialAt start}
  {fibre : RootFibre data start} {inside : interval.Contains start}
  {hinge : RootHinge source same fibre budget inside}
  {first last : Rational} {events : Events hinge.commonBox first last}
  {names : hinge.Names} {collar : Block events} {classes : Classes names collar}

/-- Two literal word readbacks and their finite Artin comparison. -/
public abbrev WordComparison (count : Nat) :=
  (left : Word count) × {right : Word count // Artin.Equivalent left right}

set_option genInjectivity false in
/-- A hinge collar keeps its actual signed occurrence or its exact unresolved class data. -/
public inductive CollarAction (classes : Classes names collar) (orders : Orders hinge.commonBox first last) where
  /-- No original pair crosses on this collar. -/
  | quiet (none : collar.indices = []) : CollarAction classes orders
  /-- One actual indexed original crossing supplies its signed finite rank generator. -/
  | single (pair : Occurrence names collar) (only : collar.indices = [pair.1.val])
      (exchange : collar.SingletonExchange pair.1.val) (same : exchange.crossing = pair.2.1)
      (ranked : exchange.Ranked) : CollarAction classes orders
  /-- Inspect the entire actual simultaneous class and retain its structural or quiet-pair outcome. -/
  | simultaneous (only : classes.groups.length = 1) (index : Fin classes.groups.length)
      (outcome : TriangleOutcome (classes.groups.get index) orders) : CollarAction classes orders
  /-- Several distinct phase classes require the retained adjacent seam outcomes before word normalization. -/
  | seams (more : classes.groups.length ≠ 1) (a b : Fin (count * count)) (tail : List (Fin (count * count)))
      (indices : collar.indices = a :: b :: tail) : CollarAction classes orders

/-- Read the exact saved singleton from the already materialized phase-class bank. -/
private def singletonAction (classes : Classes names collar) (orders : Orders hinge.commonBox first last)
    (pair : Fin (count * count)) (only : collar.indices = [pair]) : CollarAction classes orders :=
  match found : classes.groups with
  | [] => by
    have kept := Purelib.Data.List.Permutation.map (fun item => item.1.val) classes.permutation
    rw [occurrences_indices names collar, found] at kept
    exact Nat.noConfusion ((congrArg List.length only).symm.trans (Purelib.Data.List.Permutation.length_eq kept))
  | group :: _ => by
    let entry := group.representative
    let selectedIndex := entry.1.val
    have active : selectedIndex ∈ [pair] :=
      Eq.mp (congrArg (fun rows => selectedIndex ∈ rows) only) entry.1.property
    have same := Purelib.Data.List.Membership.mem_singleton.mp active
    have exactOnly : collar.indices = [entry.1.val] := only.trans (congrArg (fun index => [index]) same.symm)
    let exchange := collar.singletonExchange orders entry.2.1 exactOnly
    exact .single entry exactOnly exchange (collar.singletonExchange_crossing orders entry.2.1 exactOnly)
      (exchange.ranked orders)

/-- Select the original singleton rank or the actual simultaneous class without exchanging event indices. -/
public def classifyCollar (names : hinge.Names) (collar : Block events) (classes : Classes names collar)
    (orders : Orders hinge.commonBox first last) : CollarAction classes orders :=
  match found : collar.indices with
  | [] => .quiet found
  | [pair] => singletonAction classes orders pair found
  | a :: b :: tail =>
    if one : classes.groups.length = 1 then
      have positive : 0 < classes.groups.length := one.symm ▸ Nat.zero_lt_succ 0
      let index : Fin classes.groups.length := ⟨0, positive⟩
      .simultaneous one index (inspectTriangle (classes.groups.get index) orders)
    else .seams one a b tail found

/-- Read an already checked generic three-strand comparison at its original collar and rank. -/
public def paidTripleWords {strands : Nat} {boxes : Fin strands → Purelib.Geometry.Rational.Box}
    {initial final : Rational} {events : Events boxes initial final} {block : Block events}
    {orders : Orders boxes initial final} {left middle right : Fin strands}
    {frame : FrameTriple boxes initial final events left middle right}
    (located : frame.InCollar block orders) (comparison : located.Comparison) : Option (WordComparison strands) :=
  match comparison.1 with
  | .invalid _ _ => none
  | .valid quiet =>
    let isolated := located.isolated quiet
    some ⟨located.localFrame.leftWord isolated,
      ⟨located.localFrame.rightWord isolated, located.localFrame.words_artin isolated⟩⟩

/-- Read the original Artin comparison of this specific simultaneous class when its check passed. -/
private def triangleWords {orders : Orders hinge.commonBox first last} {phaseClass : PhaseClass names collar}
    (outcome : TriangleOutcome phaseClass orders) : Option (WordComparison count) :=
  Sum.elim (fun _ => none) (fun ready => paidTripleWords ready.2.1.located ready.2.2) outcome

/-- Read the two original words and finite Artin comparison when this exact collar is paid. -/
public def CollarAction.words? {orders : Orders hinge.commonBox first last}
    (action : CollarAction classes orders) : Option (WordComparison count) :=
  match action with
  | .quiet _ => some ⟨[], ⟨[], .refl []⟩⟩
  | .single _ _ _ _ ranked => some ⟨ranked.word, ⟨ranked.word, .refl _⟩⟩
  | .seams _ _ _ _ _ => none
  | .simultaneous _ _ outcome => triangleWords outcome

set_option genInjectivity false in
/-- Exact phase classes, adjacent seam outcomes and supported word readbacks on one original collar. -/
public structure CollarResult (names : hinge.Names) (collar : Block events)
    (orders : Orders hinge.commonBox first last) where
  /-- The cached algebraic order of all original signed phase occurrences. -/
  classes : Classes names collar
  /-- The exact original sorting used to produce the finite class bank. -/
  classes_eq : classes = orderPhases names collar
  /-- The original paid or unresolved adjacent-gap attempts of the same class bank. -/
  schedule : Schedule names collar classes
  /-- The actual localized Artin action or its retained obstruction. -/
  action : CollarAction classes orders

/-- Prepare the literal class bank once and use it for both seam payment and word normalization. -/
public def prepareCollar (names : hinge.Names) (collar : Block events)
    (orders : Orders hinge.commonBox first last) : CollarResult names collar orders :=
  let classes := orderPhases names collar
  ⟨classes, rfl, prepareSchedule names collar classes, classifyCollar names collar classes orders⟩

set_option genInjectivity false in
/-- Normalization outcomes on all original hinge collars with one shared original root-name bank. -/
public structure Normalization (hinge : RootHinge source same fibre budget inside)
    (orders : Orders hinge.commonBox first last) (events : Events hinge.commonBox first last) where
  /-- The exact original indexed hinge names and their retained common states. -/
  names : hinge.Names
  /-- Confirmation that the same actual common states supplied all names. -/
  names_eq : names = hinge.rootNames
  /-- The original ordered collars with their complete geometric outcomes. -/
  collars : List ((collar : Block events) × CollarResult names collar orders)
  /-- Reading the collars returns their exact original order and identity. -/
  collars_eq : collars.map Sigma.fst = events.blocks

/-- Read the complete original collar list using the shared retained names at this junction. -/
public def normalize (hinge : RootHinge source same fibre budget inside)
    (orders : Orders hinge.commonBox first last) (events : Events hinge.commonBox first last) :
    Normalization hinge orders events := by
  let names := hinge.rootNames
  let build (collar : Block events) := (⟨collar, prepareCollar names collar orders⟩ :
    (kept : Block events) × CollarResult names kept orders)
  refine ⟨names, rfl, events.blocks.map build, ?_⟩
  rw [Purelib.Data.List.Map.map_map]
  exact Purelib.Data.List.Map.map_id _

/-- Concatenate paid collar words in their exact original traversal order. -/
private def collaredWords {orders : Orders hinge.commonBox first last}
    (collars : List ((collar : Block events) × CollarResult names collar orders)) :
    Option (WordComparison count) :=
  match collars with
  | [] => some ⟨[], ⟨[], .refl []⟩⟩
  | head :: tail =>
    head.2.action.words?.bind fun first =>
      (collaredWords tail).map fun rest =>
        ⟨first.1 ++ rest.1, ⟨first.2.val ++ rest.2.val, first.2.property.append rest.2.property⟩⟩

/-- Read whole hinge words once every original collar has a paid normalization. -/
public def Normalization.words? {orders : Orders hinge.commonBox first last}
    (normalization : Normalization hinge orders events) : Option (WordComparison count) :=
  collaredWords normalization.collars

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootHinge
