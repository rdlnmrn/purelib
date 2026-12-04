module

public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
public import Purelib.Approximation.Gaussian.Process.Observation
import Purelib.Approximation.Gaussian.Process.Observation.Operations
import Purelib.Approximation.Gaussian.Process.Observation.Addition
import Purelib.Approximation.Gaussian.Request.Addition
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Cached process observations of an ordered sum -/

public section

namespace Purelib.Approximation.Gaussian.Coherent.Additive.Sum

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Norm.Sum
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)

/-- Assemble the actual ordered sum from the original cached source observations. -/
private def observeSum {Index : Type} (heads : Index → CoherentNamed)
    (entries : (index : Index) → (state : (heads index).name.process.State) ×
      Process.Observation (heads index).name.process state) (word : List Index) :
    let whole := sumList (word.map heads)
    (state : whole.name.process.State) ×
      {saved : Process.Observation whole.name.process state //
        saved.witness.val = Basic.gaussianSum (word.map fun index => (entries index).2.witness.val)} := by
  induction word with
  | nil =>
      exact ⟨(), Process.Observation.exact 0, rfl⟩
  | cons index tail rest =>
      let first := entries index
      let saved := first.2.add rest.2.val
      refine ⟨(first.1, rest.1), saved, ?_⟩
      change first.2.witness.val + rest.2.val.witness.val =
        first.2.witness.val + Basic.gaussianSum (tail.map fun index => (entries index).2.witness.val)
      rw [rest.2.property]

/-- Adopt original cached source observations in the same retained ordered fold.

The fold state pairs exactly the original occurrence states. Its witness is
the sum of their retained witnesses, and its enclosure is assembled from
the original cached balls without calling the underlying processes again.
-/
def ObservedFold.observe {Index : Type} {heads : Index → CoherentNamed}
    {views : Index → GeometricApproximation} {word : List Index}
    (fold : ObservedFold heads views word)
    (entries : (index : Index) → (state : (heads index).name.process.State) ×
      Process.Observation (heads index).name.process state) :
    (state : fold.1.name.process.State) ×
      {saved : Process.Observation fold.1.name.process state //
        saved.witness.val = Basic.gaussianSum (word.map fun index => (entries index).2.witness.val)} :=
  fold.2.2.property.1.symm ▸ observeSum heads entries word

section ObservationRadius

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Gaussian.Request.Basic (Name)

/-- The finite ordered sum radius is paid by one quarter for each remaining occurrence. -/
private theorem observeSum_radius_lt {Index : Type} (heads : Index → CoherentNamed)
    (entries : (index : Index) → (state : (heads index).name.process.State) ×
      Process.Observation (heads index).name.process state)
    (word : List Index) {target : Rational} (positive : 0 < target)
    (paid : ∀ index ∈ word, (entries index).2.ball.radiusSq < quarterRadius target word.length) :
    (observeSum heads entries word).2.val.ball.radiusSq < target := by
  induction word generalizing target with
  | nil => exact positive
  | cons index tail step =>
      let input := Name.additiveInputTarget target
      have inputPositive : 0 < input := Fraction.Order.Field.div_pos_direct positive (by decide)
      have split : quarterRadius target (index :: tail).length = quarterRadius input tail.length := by
        have one : quarterRadius target 1 = input := by
          change target / (4 : Rational) ^ 1 = target / 4
          rw [pow_one]
        rw [List.length_cons, Nat.add_comm, quarterRadius_add, one]
      apply Name.add_radius_lt
      · have headPaid := paid index (List.Mem.head _)
        rw [split] at headPaid
        exact headPaid.trans_le (quarterRadius_le_scale inputPositive.le _)
      · apply step inputPositive
        intro next membership
        have tailPaid := paid next (List.Mem.tail _ membership)
        rw [split] at tailPaid
        exact tailPaid

/-- Paid original occurrence balls give a paid original ordered sum observation.

The bound uses the original Gaussian sum process's quarter allowance at each
node. The observation only composes the supplied retained occurrence balls.
-/
theorem ObservedFold.observe_radius_lt {Index : Type} {heads : Index → CoherentNamed}
    {views : Index → GeometricApproximation} {word : List Index}
    (fold : ObservedFold heads views word)
    (entries : (index : Index) → (state : (heads index).name.process.State) ×
      Process.Observation (heads index).name.process state)
    {target : Rational} (positive : 0 < target)
    (paid : ∀ index ∈ word, (entries index).2.ball.radiusSq < quarterRadius target word.length) :
    (fold.observe entries).2.val.ball.radiusSq < target := by
  let value := Basic.gaussianSum (word.map fun index => (entries index).2.witness.val)
  let Snapshot (head : CoherentNamed) :=
    (state : head.name.process.State) × { item : Process.Observation head.name.process state //
      item.witness.val = value }
  have radius_transport {old fresh : CoherentNamed} (same : old = fresh) (observed : Snapshot old) :
      (same ▸ observed : Snapshot fresh).2.val.ball.radiusSq = observed.2.val.ball.radiusSq := by
    cases same
    rfl
  unfold ObservedFold.observe
  exact (radius_transport fold.2.2.property.1.symm (observeSum heads entries word)).trans_lt
    (observeSum_radius_lt heads entries word positive paid)

end ObservationRadius

end Purelib.Approximation.Gaussian.Coherent.Additive.Sum
