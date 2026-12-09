module

public import Purelib.RootIsolation.Exact.Ownership.Endpoint
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Search
import Purelib.RootIsolation.State.WindingOne.Comparison
import Purelib.Geometry.Rational.Box.Separation
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Matching a transported fibre to its independently isolated endpoint

The degree-indexed scan retains the actual assignments from the transported
family to the original target partition. Disjoint transported owners supply
separated common refinements. Winding four in an original target box excludes
two such refinements, giving an executable finite inverse.
-/

namespace Purelib.RootIsolation.Exact.Ownership.Endpoint

open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {p : CoefficientPolynomial} {input : FTA.Squarefree.Input p}
  {localBoxes : Fin p.natDegree → Box}

/-- The retained degree-indexed forward and inverse readback between two original endpoint families. -/
public structure Matching (target : FTA.Squarefree.Preparation input)
    (transported : (index : Fin p.natDegree) → Track.Basic.WindingOneTrack p (localBoxes index)) where
  /-- Each original indexed occurrence retains its own actual endpoint assignment. -/
  assignments : DependentVector (fun index => Endpoint target (transported index))
  /-- The executable forward and inverse maps between the two complete families. -/
  bijection : Purelib.Data.Fin.Bijection p.natDegree p.natDegree
  /-- The forward map reads the same original assignment selected at this occurrence. -/
  forward_eq : ∀ index, bijection.forward index = (assignments.get index).targetIndex

constructive_injectivity Matching

/-- Read the exact original target track at the same retained degree index. -/
public theorem targetStrictAt {target : FTA.Squarefree.Preparation input} {localBox : Box}
    {source : Track.Basic.WindingOneTrack p localBox} (endpoint : Endpoint target source) :
    endpoint.localized.owner.refined.box.StrictInterior
      (target.boxes.isolation.trackAt endpoint.targetIndex).initial.box := by
  rw [Exact.Basic.Output.trackAt, endpoint.trackIndex_eq]
  exact endpoint.targetStrict

/-- Match the original separated transported family to the independently isolated target fibre.

Each endpoint assignment is materialized once. Two selected refinements in
distinct original transported boxes cannot belong to one original target
owner. Finite inversion therefore consumes the retained forward map.
-/
public def Matching.ofTracks (target : FTA.Squarefree.Preparation input)
    (transported : (index : Fin p.natDegree) → Track.Basic.WindingOneTrack p (localBoxes index))
    (separated : ∀ left right, left ≠ right →
      (transported left).initial.box.Separated (transported right).initial.box) :
    Matching target transported := by
  let assignments := DependentVector.ofFn (fun index => Endpoint.ofTrack target (transported index))
  let forward (index : Fin p.natDegree) := (assignments.get index).targetIndex
  have injective : Function.Injective forward := by
    intro first last same
    by_cases equal : first = last
    · exact equal
    · let left := assignments.get first
      let right := assignments.get last
      have firstInside := left.targetStrictAt
      have lastInside := right.targetStrictAt
      change left.targetIndex = right.targetIndex at same
      rw [← same] at lastInside
      have apart := (separated first last equal).of_refines
        (Box.Refinement.StrictInterior.refines left.sourceStrict)
        (Box.Refinement.StrictInterior.refines right.sourceStrict)
      have unique := State.WindingOne.Comparison.not_separated_inside_winding_one input
        (target.boxes.isolation.trackAt left.targetIndex).initial
        left.localized.owner.refined right.localized.owner.refined (Box.Refinement.StrictInterior.refines firstInside)
        (Box.Refinement.StrictInterior.refines lastInside)
      exact (unique apart).elim
  exact ⟨assignments, Purelib.Data.Fin.Bijection.ofInjectiveEndomap forward injective, fun _ => rfl⟩

/-- The forward readback and the actual common state belong to the same two endpoint owners. -/
public theorem Matching.targetStrict {target : FTA.Squarefree.Preparation input}
    {transported : (index : Fin p.natDegree) → Track.Basic.WindingOneTrack p (localBoxes index)}
    (matching : Matching target transported) (index : Fin p.natDegree) :
    (matching.assignments.get index).localized.owner.refined.box.StrictInterior
      (target.boxes.isolation.trackAt (matching.bijection.forward index)).initial.box := by
  rw [matching.forward_eq index]
  exact (matching.assignments.get index).targetStrictAt

end Purelib.RootIsolation.Exact.Ownership.Endpoint
