module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Hinge.Phase.Words
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Phase.WindowSchedule.Collar
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation

/-! # Compare the original signed words in the exact subcollars of a hinge phase schedule -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootHinge

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Bivariate
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Owner.Family.Basic (OwnerFamily)
open Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
open PhaseOrder.WindowSchedule (ClassCollar MissingCut locateClass)

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval}
  {bounds : data.RootBounds} {budget : RootStepBudget bounds} {count : Nat}
  {polynomial : CoefficientPolynomial} {source : OwnerFamily polynomial count}
  {start : Rational} {same : polynomial = data.polynomialAt start}
  {fibre : RootFibre data start} {inside : interval.Contains start}
  {hinge : RootHinge source same fibre budget inside}
  {first last : Rational} {events : Events hinge.commonBox first last}
  {names : hinge.Names} {collar : Block events} {classes : Classes names collar}
  {orders : Orders hinge.commonBox first last}

variable {center : Fin classes.groups.length}

/-- A hinge subcollar uses the original phase-row indices and the same class bank. -/
public abbrev LocatedClass (classes : Classes names collar) (center : Fin classes.groups.length) :=
  ClassCollar collar (fun entry : Occurrence names collar => entry.1.val) classes center

namespace LocatedClass

/-- A single entry remains in its paid child using the membership of the same original cached class. -/
public theorem entry_active (located : LocatedClass classes center)
    (entry : Fin (classes.groups.get center).entries.length) :
    ((classes.groups.get center).entries.get entry).1.1.val ∈ located.block.indices := by
  let group := classes.groups.get center
  have member : (group.entries.get entry).1 ∈ group.members :=
    Purelib.Data.List.Map.mem_map.mpr ⟨group.entries.get entry, List.get_mem group.entries entry, rfl⟩
  exact (located.classifies center member).mpr rfl

/-- The located child has precisely the literal original pair rows of its one retained class. -/
public theorem mem_indices_iff (located : LocatedClass classes center) {pair : Fin (count * count)} :
    pair ∈ located.block.indices ↔
      ∃ item ∈ (classes.groups.get center).members, item.1.val = pair := by
  constructor
  · intro active
    obtain ⟨crossing, found⟩ := located.block.crossing_of_mem active
    have window := (located.block.mem_indices found).mp active
    have parent := (collar.mem_indices found).mpr
      ⟨located.contained.1.trans_lt window.1, window.2.trans_le located.contained.2⟩
    let read := fun item : Occurrence names collar => item.1.val
    have retained : pair ∈ (occurrences names collar).map read := by
      rw [occurrences_indices names collar]
      exact parent
    have permuted := Permutation.map read classes.permutation
    obtain ⟨item, grouped, exactPair⟩ := Map.mem_map.mp ((Permutation.mem_iff permuted pair).mp retained)
    obtain ⟨group, listed, member⟩ := Flatten.mem_flatMap.mp grouped
    rw [← OfFn.Basic.ofFn_getElem classes.groups] at listed
    obtain ⟨index, exactGroup⟩ := OfFn.Basic.mem_ofFn.mp listed
    have selected : item ∈ (classes.groups.get index).members := by
      change classes.groups.get index = group at exactGroup
      rw [exactGroup]
      exact member
    change item.1.val = pair at exactPair
    have selectedIndex : item.1.val ∈ located.block.indices := exactPair.symm ▸ active
    have same := (located.classifies index selected).mp selectedIndex
    exact ⟨item, same ▸ selected, exactPair⟩
  · intro ⟨item, member, exactPair⟩
    exact exactPair ▸ (located.classifies center member).mpr rfl

end LocatedClass

set_option genInjectivity false in
/-- The signed geometry of one paid class at its original, possibly smaller, collar. -/
public inductive ClassAction (located : LocatedClass classes center)
    (orders : Orders hinge.commonBox first last) where
  /-- The exact original singleton row and its signed adjacent rank exchange. -/
  | single
      (only : located.block.indices = [(classes.groups.get center).representative.1.val])
      (exchange : located.block.SingletonExchange (classes.groups.get center).representative.1.val)
      (same : exchange.crossing = (classes.groups.get center).representative.2.1)
      (ranked : exchange.Ranked) : ClassAction located orders
  /-- The original whole class yields a geometric triple result or its typed structural obstruction. -/
  | simultaneous (outcome : TriangleOutcomeIn (classes.groups.get center) located.block orders) :
      ClassAction located orders

/-- Compare one exact selected phase class using the same common roots and paid old and new chart cut orders. -/
public def compareClass (located : LocatedClass classes center) (orders : Orders hinge.commonBox first last) :
    ClassAction located orders := by
  let group := classes.groups.get center
  let representative := group.representative
  let index := representative.1.val
  have member := (located.classifies center group.present).mpr rfl
  match found : located.block.indices with
  | [] =>
    exact False.elim (List.not_mem_nil (Eq.mp (congrArg (fun list => index ∈ list) found) member))
  | [pair] =>
    have singleton : index ∈ [pair] := Eq.mp (congrArg (fun list => index ∈ list) found) member
    have same := Purelib.Data.List.Membership.mem_singleton.mp singleton
    have only : located.block.indices = [index] := found.trans (congrArg (fun value => [value]) same.symm)
    let exchange := located.block.singletonExchange orders representative.2.1 only
    exact .single only exchange (located.block.singletonExchange_crossing orders representative.2.1 only)
      (exchange.ranked orders)
  | _ :: _ :: _ =>
    exact .simultaneous (inspectTriangleIn group located.block located.entry_active orders)

/-- Read a paid word pair while keeping the original class outcome available in the input. -/
public def ClassAction.words? {located : LocatedClass classes center}
    (action : ClassAction located orders) : Option (WordComparison count) :=
  match action with
  | .single _ _ _ ranked => some ⟨ranked.word, ⟨ranked.word, .refl _⟩⟩
  | .simultaneous outcome =>
    Sum.elim (fun _ => none) (fun ready => paidTripleWords ready.2.1.located ready.2.2) outcome

/-- One original class has an exact retained failed adjacent seam or a complete localized comparison. -/
public abbrev ClassResult (original : CollarResult names collar orders)
    (center : Fin original.classes.groups.length) :=
  MissingCut original.schedule center ⊕ ((located : LocatedClass original.classes center) × ClassAction located orders)

/-- Check the actual cached neighboring seam requests and compare the selected original class in its exact child. -/
public def inspectClass (original : CollarResult names collar orders) (center : Fin original.classes.groups.length) :
    ClassResult original center :=
  match locateClass (fun item => item.2.1.property) (fun item => item.1.property)
      (fun item stage => item.2.2.window stage) original.schedule center with
  | .inr blocked => .inl blocked
  | .inl located => .inr ⟨located, compareClass located orders⟩

set_option genInjectivity false in
/-- Refine an original collar only when its word comparison needs the actual adjacent class schedule. -/
public inductive RefinedCollar (original : CollarResult names collar orders) where
  /-- Use the already retained original word or simultaneous class outcome. -/
  | uncut : RefinedCollar original
  /-- Inspect every original class, in the original sorted class order. -/
  | separated (bank : DependentVector fun index => ClassResult original index) : RefinedCollar original

/-- Retain the original resolved collar, or locate and compare all its original classes independently. -/
public def refineCollar (original : CollarResult names collar orders) : RefinedCollar original :=
  match original.action with
  | .seams _ _ _ _ _ => .separated (DependentVector.ofFn (inspectClass original))
  | _ => .uncut

/-- Concatenate exact paid word pairs in their existing order. -/
public def appendWords {count : Nat} : List (Option (WordComparison count)) → Option (WordComparison count)
  | [] => some ⟨[], ⟨[], .refl []⟩⟩
  | first :: rest => first.bind fun head =>
    (appendWords rest).map fun tail =>
      ⟨head.1 ++ tail.1, ⟨head.2.val ++ tail.2.val, head.2.property.append tail.2.property⟩⟩

/-- Read the ordered word comparison if every relevant original class has paid its comparison. -/
public def RefinedCollar.words? {original : CollarResult names collar orders}
    (refined : RefinedCollar original) : Option (WordComparison count) :=
  match refined with
  | .uncut => original.action.words?
  | .separated bank => appendWords (List.ofFn fun index =>
    (bank.get index).elim (fun _ => none) (fun selected => selected.2.words?))

set_option genInjectivity false in
/-- Refine the original hinge collars, retaining every original phase, chart, and attempted split. -/
public structure RefinedNormalization (original : Normalization hinge orders events) where
  /-- The original collar sequence with the results of reading each original schedule. -/
  collars : List ((entry : (block : Block events) × CollarResult original.names block orders) × RefinedCollar entry.2)
  /-- Every original collar and its stored phase and chart data remain in the exact original order. -/
  collars_eq : collars.map Sigma.fst = original.collars

/-- Attach the adjacent-cut refinement to every exact original hinge collar. -/
public def Normalization.refineSeams (original : Normalization hinge orders events) :
    RefinedNormalization original := by
  let refineOne (entry : (block : Block events) × CollarResult original.names block orders) :
      (old : (block : Block events) × CollarResult original.names block orders) × RefinedCollar old.2 :=
    ⟨entry, refineCollar entry.2⟩
  refine ⟨original.collars.map refineOne, ?_⟩
  rw [Purelib.Data.List.Map.map_map]
  exact Purelib.Data.List.Map.map_id _

/-- Read a finite Artin comparison of the entire hinge using the exact order of original collars and classes. -/
public def RefinedNormalization.words? {original : Normalization hinge orders events}
    (refined : RefinedNormalization original) : Option (WordComparison count) :=
  appendWords (refined.collars.map (fun entry => entry.2.words?))

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootHinge
