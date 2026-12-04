module

public import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Automatic

/-! # Automatic and submitted tetrahedral pair preparations -/

namespace Purelib.Geometry.Space.Box.Partition.Tetrahedra

variable {box : Box}

set_option genInjectivity false in
/-- Choose how to propose intersections of the original tetrahedra. -/
public inductive ProposalSource (partition : Partition box) where
  /-- Build and check a compact automatic bank for the original leaves. -/
  | automatic
  /-- Check each original submitted pair and keep its complete attempt. -/
  | submitted (proposals : Proposals partition)

set_option genInjectivity false in
/-- The checked pair inspection retains the data specific to its original source. -/
public inductive PairInspection (partition : Partition box) where
  /-- The automatic leaf bank with its original strict gaps and inspected rows. -/
  | automatic (bank : AutomaticInspection partition)
  /-- All original submitted attempts, in original tetrahedron-pair order. -/
  | submitted (entries : Inspection partition)

namespace ProposalSource

variable {partition : Partition box}

/-- Run the verification preparation selected for the original subdivision. -/
public def inspect : ProposalSource partition → PairInspection partition
  | .automatic => .automatic (inspectAutomatic partition)
  | .submitted proposals => .submitted (Tetrahedra.inspect partition proposals)

/-- A selected automatic proposal reads the actual compressed leaf bank. -/
public theorem inspect_automatic (partition : Partition box) :
    (ProposalSource.automatic : ProposalSource partition).inspect = .automatic (inspectAutomatic partition) := (rfl)

end ProposalSource

namespace PairInspection

variable {partition : Partition box}

/-- Every original input pair has a certified common face in the retained inspection. -/
@[expose] public def Ready : PairInspection partition → Prop
  | .automatic bank => bank.Ready
  | .submitted entries => ∀ pair, (entries.get pair).outcome.Accepted

set_option genInjectivity false in
/-- The exact complete result, or one original failed pair and its retained refutation. -/
public inductive Outcome (inspection : PairInspection partition) where
  /-- The retained inspection certifies every original tetrahedron pair. -/
  | certified (ready : inspection.Ready)
  /-- The automatic bank retains a failed outcome at the original leaf and local tetrahedron indices. -/
  | automatic (bank : AutomaticInspection partition) (retained : inspection = .automatic bank)
      (first last : Fin partition.leaves.length) (pair : Fin (6 * 6))
      (failure : ¬ ((bank.get first).get last).Accepted pair)
  /-- The submitted bank retains its first failed original flattened tetrahedron-pair index. -/
  | submitted (entries : Inspection partition) (retained : inspection = .submitted entries)
      (pair : Fin ((partition.leaves.length * 6) * (partition.leaves.length * 6)))
      (failure : ¬ (entries.get pair).outcome.Accepted)

/-- Verify the retained inspection using its original coverage and failure order. -/
public def verify (inspection : PairInspection partition) : Outcome inspection :=
  match inspection with
  | .automatic bank =>
    match bank.verify with
    | .certified ready => .certified ready
    | .unresolved first last pair failure => .automatic bank rfl first last pair failure
  | .submitted entries =>
    match Tetrahedra.verify entries with
    | .valid ready => .certified ready
    | .invalid pair failure => .submitted entries rfl pair failure

/-- Read checked faces at the original tetrahedron indices from either retained inspection. -/
public def checkedFaces (inspection : PairInspection partition) (ready : inspection.Ready) :
    CheckedFaces partition :=
  match inspection with
  | .automatic bank => bank.checkedFace ready
  | .submitted entries => Tetrahedra.checkedFace entries ready

end PairInspection

end Purelib.Geometry.Space.Box.Partition.Tetrahedra
