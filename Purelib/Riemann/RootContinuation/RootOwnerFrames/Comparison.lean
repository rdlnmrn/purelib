module

public import Purelib.Riemann.RootContinuation.RootOwnerFrames
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Fin.Bijection.Search

/-!
# Checked comparisons of complete occurrence frames

Classification in a complete target frame compares every retained source
occurrence with its actual target name. Distinguishability proves that the
stored target indices form a finite bijection.
-/

public section

namespace Purelib.Riemann.RootContinuation.RootOwnerFrames.OccurrenceFrame

open Purelib.Data
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence

variable {Occurrence : Type} {name : Occurrence → Name.Basic.Named} {count : Nat}

/-- Materialized classifications of all original source occurrences in the same complete target frame. -/
@[expose] def Comparison (first last : OccurrenceFrame Occurrence name count) : Type 1 :=
  Vector.DependentVector fun index =>
    NameSelection (fun target => name (last.owners target)) (name (first.owners index))

namespace Comparison

variable {first last : OccurrenceFrame Occurrence name count}

/-- Read one stored classification of the same original source occurrence. -/
@[expose] def row (comparison : Comparison first last) (index : Fin count) :
    NameSelection (fun target => name (last.owners target)) (name (first.owners index)) := comparison.get index

/-- Read the actual retained target index assigned to an original source occurrence. -/
@[expose] def target (comparison : Comparison first last) (index : Fin count) : Fin count :=
  (comparison.row index).index

/-- The stored comparison retains the complete root-program agreement at its actual target index. -/
def equivalent (comparison : Comparison first last) (index : Fin count) :
    NamedEquivalent (name (first.owners index)) (name (last.owners (comparison.target index))) :=
  (comparison.row index).equivalent

/-- Transport the stored program comparison to an equal source frame and its same selected target label.

Both equalities preserve the original classification row and its complete
operational comparison. No source occurrence or target label is selected
again during this transport.
-/
def equivalent_of_eq (comparison : Comparison first last) (source : OccurrenceFrame Occurrence name count)
    (sameSource : first = source) (index target : Fin count) (sameTarget : comparison.target index = target) :
    NamedEquivalent (name (source.owners index)) (name (last.owners target)) :=
  (comparison.equivalent index).transport
    (congrArg (fun frame => name (frame.owners index)) sameSource)
    (congrArg (fun label => name (last.owners label)) sameTarget)

/-- Equal stored target labels force equality of the same original source labels. -/
theorem target_injective (comparison : Comparison first last) {left right : Fin count}
    (same : comparison.target left = comparison.target right) : left = right := by
  have leftAgreement := comparison.equivalent left
  rewrite [same] at leftAgreement
  exact first.distinguish left right (leftAgreement.trans (comparison.equivalent right).symm)

/-- The actual stored target map and its checked bounded inverse form a complete finite frame comparison. -/
@[expose] def matching (comparison : Comparison first last) : Fin.Bijection count count :=
  Fin.Bijection.ofInjectiveEndomap comparison.target (fun _ _ same => comparison.target_injective same)

/-- The frame comparison's forward bijection reads the same stored classification index. -/
theorem matching_forward (comparison : Comparison first last) (index : Fin count) :
    comparison.matching.forward index = comparison.target index := rfl

/-- Classify every retained source occurrence once in the same supplied complete target frame. -/
def ofFrames (first last : OccurrenceFrame Occurrence name count) : Comparison first last :=
  Vector.DependentVector.ofFn fun index => last.select (first.owners index)

end Comparison

end Purelib.Riemann.RootContinuation.RootOwnerFrames.OccurrenceFrame
