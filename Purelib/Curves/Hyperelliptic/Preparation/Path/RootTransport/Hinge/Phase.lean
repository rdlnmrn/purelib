module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Hinge
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Collar.Partition
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Phase.Sort
public import Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange.Phase.WindowSchedule
public import Purelib.Riemann.RootContinuation.CoherentRoot
import Purelib.RootIsolation.Track.Transport
import Purelib.RootIsolation.FTA.Positive.Input
import Purelib.Data.List.Attach
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation

/-! # Phase names and paid seams on the exact common winding boxes of two affine legs -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootHinge

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Product
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Rotation (AlgebraicReading)
open Purelib.Polynomial.Dense.Bivariate
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Owner.Family.Basic (OwnerFamily)
open Purelib.RootIsolation.Owner.Family.Transport (castOwnerFamily)
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)
open Purelib.RootIsolation.Progressive.Braid.Projected.DirectionChange
open Purelib.Riemann.RootContinuation

variable {family : Basic.DenseBivariate Canonical} {origin direction : Canonical}
  {interval : Interval.Bounds} {data : Prepared family origin direction interval}
  {bounds : data.RootBounds} {budget : RootStepBudget bounds} {count : Nat}
  {polynomial : CoefficientPolynomial} {source : OwnerFamily polynomial count}
  {start : Rational} {same : polynomial = data.polynomialAt start}
  {fibre : RootFibre data start} {inside : interval.Contains start}

/-- Start the previous terminal owner's exact refinement program at the retained common winding state. -/
public def commonTrack (hinge : RootHinge source same fibre budget inside) (index : Fin count) :
    WindingOneTrack (data.polynomialAt start) ((castOwnerFamily same source).owner index).box :=
  (fibre.restartTrack ((castOwnerFamily same source).owner index)).atState (hinge.entries.get index).overlap.refined

/-- The actual common winding box is the initial box of this same labelled refinement track. -/
public theorem commonTrack_box (hinge : RootHinge source same fibre budget inside) (index : Fin count) :
    (hinge.commonTrack index).initial.box = hinge.commonBox index := by
  unfold commonTrack
  rw [WindingOneTrack.atState_initial]

/-- Every original hinge root label has its cached algebraic name on the actual common refinement. -/
public abbrev Names (hinge : RootHinge source same fibre budget inside) :=
  DependentVector (fun index : Fin count => CoherentRoot.CertifiedName (hinge.commonTrack index))

/-- Name every hinge root once using the exact shared fibre's original degree positivity. -/
public def rootNames (hinge : RootHinge source same fibre budget inside) : hinge.Names :=
  DependentVector.ofFn (fun index =>
    CoherentRoot.certifiedName (hinge.commonTrack index) fibre.input.degreePositive)

variable {hinge : RootHinge source same fibre budget inside}

/-- Read the actual common root sidecar at the unchanged original finite label. -/
@[expose] public def algebraicReading (names : hinge.Names) (index : Fin count) : AlgebraicReading :=
  AlgebraicReading.ofRoot (names.get index) fibre.input.toPositive

/-- The retained sidecar reads the original name's exact sample at every stage. -/
public theorem algebraicReading_sample (names : hinge.Names) (index : Fin count) (stage : Nat) :
    (algebraicReading names index).sample stage = (names.get index).approximation.sample stage :=
  AlgebraicReading.ofRoot_sample (names.get index) fibre.input.toPositive stage

/-- All samples belong to the shared box strictly inside both original endpoint owners. -/
public theorem algebraicReading_inside (names : hinge.Names) (index : Fin count) (stage : Nat) :
    (hinge.commonBox index).Contains ((algebraicReading names index).sample stage) := by
  rw [algebraicReading_sample, ← hinge.commonTrack_box]
  exact (names.get index).sample_initial_inside stage

variable {first last : Rational} {events : Events hinge.commonBox first last} (names : hinge.Names)

/-- An original crossing row and its algebraic phase, with the stored original sign and both root streams. -/
public abbrev Phase (events : Events hinge.commonBox first last) (pair : Fin (count * count)) :=
  (crossing : {value : Crossing first last (hinge.commonBox (Code.left pair)) (hinge.commonBox (Code.right pair)) //
    events.get pair = .crossing value}) ×
      crossing.val.Phase (algebraicReading names (Code.left pair)) (algebraicReading names (Code.right pair))

/-- Query the actual pair row and compute its phase using the common names only when it crosses. -/
public def phaseAt? (events : Events hinge.commonBox first last) (pair : Fin (count * count)) :
    Option (Phase names events pair) :=
  match found : events.get pair with
  | .crossing crossing => some ⟨⟨crossing, found⟩,
      crossing.phase (algebraicReading names (Code.left pair)) (algebraicReading names (Code.right pair))
        (algebraicReading_inside names (Code.left pair)) (algebraicReading_inside names (Code.right pair))⟩
  | _ => none

variable (collar : Block events)

/-- Every original collar occurrence reads an actual crossing in the original event bank. -/
public theorem phaseAt?_present {pair : Fin (count * count)} (member : pair ∈ collar.indices) :
    phaseAt? names events pair ≠ none := by
  obtain ⟨crossing, found⟩ := collar.crossing_of_mem member
  unfold phaseAt?
  split
  · exact Option.some_ne_none _
  · rename_i missed
    exact (missed crossing found).elim

/-- The retained phase always lies strictly between the original collar's rational cuts. -/
public theorem phase_in_collar {pair : Fin (count * count)} (phase : Phase names events pair)
    (member : pair ∈ collar.indices) (stage : Nat) :
    collar.interval.lower < (phase.2.source.sample stage).re ∧
      (phase.2.source.sample stage).re < collar.interval.upper := by
  have window := phase.2.window stage
  have paid := (collar.mem_indices phase.1.property).mp member
  exact ⟨paid.1.trans_le window.1, window.2.trans_lt paid.2⟩

/-- The original collar membership follows the exact indexed phase and its stored sign. -/
public abbrev Occurrence :=
  (pair : {index : Fin (count * count) // index ∈ collar.indices}) × Phase names events pair.val

/-- Select the original phase attached to the indexed occurrence, preserving the sampled root names. -/
private def occurrence (pair : {index : Fin (count * count) // index ∈ collar.indices}) :
    Occurrence names collar :=
  match found : phaseAt? names events pair.val with
  | some phase => ⟨pair, phase⟩
  | none => False.elim (phaseAt?_present names collar pair.property found)

/-- Enumerate the original event rows once in the exact order of the retained collar. -/
public def occurrences : List (Occurrence names collar) :=
  collar.indices.attach.map (occurrence names collar)

/-- A selected phase keeps the exact original occurrence index. -/
private theorem occurrence_index
    (pair : {index : Fin (count * count) // index ∈ collar.indices}) :
      (occurrence names collar pair).1.val = pair.val := by
  unfold occurrence
  split
  · rfl
  · rename_i absent
    exact (phaseAt?_present names collar pair.property absent).elim

/-- The phase bank contains the exact original ordered signed-pair indices. -/
public theorem occurrences_indices :
    (occurrences names collar).map (fun entry => entry.1.val) = collar.indices := by
  unfold occurrences
  rw [Purelib.Data.List.Map.map_map]
  have agree : ∀ rows : List {index : Fin (count * count) // index ∈ collar.indices},
      rows.map ((fun item => item.1.val) ∘ occurrence names collar) = rows.map Subtype.val := by
    intro rows
    induction rows with
    | nil => rfl
    | cons pair tail later => exact congrArg₂ List.cons (occurrence_index names collar pair) later
  exact (agree collar.indices.attach).trans (Purelib.Data.List.attach_map_subtype_val _)

/-- The exact algebraic class bank retains each original occurrence and simultaneous membership. -/
public abbrev Classes :=
  PhaseOrder.Sorted (fun entry : Occurrence names collar => entry.2.2.source) (occurrences names collar)

/-- A shared phase class keeps all its actual original indexed entries. -/
public abbrev PhaseClass :=
  PhaseOrder.Group (fun entry : Occurrence names collar => entry.2.2.source)

/-- Compute the exact order using the same original pair-phase products as the within-leg transitions. -/
public def orderPhases : Classes names collar :=
  PhaseOrder.sort (fun first second => (PhaseProducts.build first.2.2 second.2.2).order) (occurrences names collar)

/-- Sorted classes preserve every original crossing and its multiplicity. -/
public theorem orderPhases_indices :
    List.Perm collar.indices (((orderPhases names collar).groups.flatMap PhaseOrder.Group.members).map
      (fun entry => entry.1.val)) := by
  have kept := Purelib.Data.List.Permutation.map (fun entry => entry.1.val) (orderPhases names collar).permutation
  rw [occurrences_indices names collar] at kept
  exact kept

/-- The original named seam requests and all of their paid or unresolved results. -/
public abbrev Schedule (classes : Classes names collar) :=
  PhaseOrder.WindowSchedule collar (fun entry => entry.1.val) (fun entry => entry.2.1.val) classes

/-- Charge each original phase seam from the single retained sorted class bank. -/
public def prepareSchedule (classes : Classes names collar) : Schedule names collar classes :=
  PhaseOrder.WindowSchedule.prepare collar (fun entry => entry.1.val) (fun entry => entry.2.1.val)
    classes (fun entry => entry.2.1.property) (fun entry => entry.1.property)

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared.RootHinge
