module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk
import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.Fin.Bijection.Path
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent

/-! Actual retained inverse samples compare with every supported prefix's
same final mesh vertex and propagated sheet. No segment, sampling bank or
point-coordinate owner is constructed to replace either supplied input. -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Entry

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget} {bank : EdgeBank mesh}
  {otherAmbient : Box} {otherCell : Geometry.Grid.ClearGrid.Cell polynomial otherAmbient}
  {otherClearance : Clearance.Box.Region.RegionClearance polynomial otherCell.box}
  {otherBudget : Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}

namespace Samples

/-- An actual edge inverse sample agrees with its actual finer path's final vertex and propagated label.

The path stays on the same original coarse edge. Its original move table
supplies every prefix step; the supplied initial move fixes the incoming
sheet in that actual table. The original coarse leaf pays all intermediate
mixed-budget comparisons, and the same inverse sample is compared through
one original direct frame move at its retained endpoint.
-/
public def equivalent_of_path
    (originalBank : EdgeBank mesh) (entry : Entry mesh.vertices) (member : entry ∈ originalBank.entries)
    (coordinates : Coordinates mesh entry) (sheet : Fin degree.value)
    (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1)
    (retained : Samples budget mesh originalBank entry member coordinates sheet time inside)
    (fineBank : EdgeBank otherMesh)
    (anchorMember : entry.first ∈ otherMesh.vertices.coordinates)
    (first : Gaussian.Basic.Canonical) (firstMember : first ∈ otherMesh.vertices.coordinates)
    (firstOnEdge : ∃ parameter, (0 ≤ parameter ∧ parameter ≤ 1) ∧ first = entry.point parameter)
    (lastMember : entry.point time ∈ otherMesh.vertices.coordinates)
    (pathEdges : List PreparedBoxBoundary.Edge)
    (path : PathEndpoints Prod.fst Prod.snd pathEdges first (entry.point time))
    (supported : ∀ key ∈ pathEdges, ∃ actual ∈ fineBank.entries, actual.key = key ∨ actual.key.swap = key)
    (contained : ∀ key ∈ pathEdges,
      (∃ parameter, (0 ≤ parameter ∧ parameter ≤ 1) ∧ key.1 = entry.point parameter) ∧
      (∃ parameter, (0 ≤ parameter ∧ parameter ≤ 1) ∧ key.2 = entry.point parameter))
    (initial : Move (mesh.vertices.cachedAt entry.first entry.firstMember).2.frame
      (otherMesh.vertices.cachedAt first firstMember).2.frame)
    (incoming : Fin degree.value) (incoming_eq : initial.targetIndex sheet = incoming) :
    NamedEquivalent retained.value.name
      (otherMesh.vertices.valueAt (entry.point time) lastMember
        ((Fin.Bijection.along (fun key => lookup key.1 key.2 fineBank.entries) pathEdges).forward incoming)).name := by
  let anchor := (mesh.vertices.cachedAt entry.first entry.firstMember).2
  let terminal := (otherMesh.vertices.cachedAt (entry.point time) lastMember).2
  let admissible := fun point : Gaussian.Basic.Canonical =>
    ∃ parameter, (0 ≤ parameter ∧ parameter ≤ 1) ∧ point = entry.point parameter
  have originalInside : ∀ point, admissible point → cell.box.Contains point := by
    intro point included
    rcases included with ⟨parameter, unit, same⟩
    exact Eq.mpr (congrArg cell.box.Contains same) (point_inside originalBank entry member unit)
  have lower : ∀ point, admissible point →
      budget.source.clearanceBound ≤ Gaussian.Norm.Basic.normSq (polynomial.eval point) :=
    fun point included => budget.parameterLower point (originalInside point included)
  have upper : ∀ point, admissible point →
      Gaussian.Norm.Basic.normSq (polynomial.eval point) ≤ budget.data.upper :=
    fun point included => budget.parameterUpper point (originalInside point included)
  have small : ∀ point, admissible point →
      Gaussian.Norm.Basic.normSq (polynomial.eval entry.first - polynomial.eval point) < budget.data.bound := by
    intro point included
    rcases included with ⟨parameter, unit, same⟩
    refine Exists.elim (originalBank.entry_supported member) ?_
    intro leaf supportedLeaf
    have sampleInside : leaf.Contains (entry.point parameter) :=
      Box.contains_line supportedLeaf.2.1 supportedLeaf.2.2 unit
    exact (congrArg (fun point : Gaussian.Basic.Canonical =>
      Gaussian.Norm.Basic.normSq (polynomial.eval entry.first - polynomial.eval point)) same).trans_lt
        (budget.leaf_movement_small supportedLeaf.1 supportedLeaf.2.1 sampleInside)
  have finalOnEdge : admissible (entry.point time) := ⟨time, inside, rfl⟩
  let direct := Move.ofFrames otherMesh.atLeastTwo anchor.frame terminal.frame anchor.separated (by
    intro label
    rewrite [anchor.bound label]
    exact small (entry.point time) finalOnEdge)
  have sourceUpper : Gaussian.Norm.Basic.normSq (polynomial.eval entry.first) ≤ otherBudget.data.upper :=
    otherBudget.parameterUpper entry.first (otherMesh.vertices.cachedAt entry.first anchorMember).1
  have word := fineBank.along_comp_anchor anchor admissible lower upper small sourceUpper
    path supported contained firstMember lastMember firstOnEdge finalOnEdge initial direct sheet
  have reached : (Fin.Bijection.along (fun key => lookup key.1 key.2 fineBank.entries) pathEdges).forward incoming =
      direct.targetIndex sheet :=
    (congrArg (Fin.Bijection.along (fun key => lookup key.1 key.2 fineBank.entries) pathEdges).forward
      incoming_eq).symm.trans word
  let compared := coordinates.move_equivalent direct sheet (fun stage => retained.original stage)
    (fun stage => retained.displacement_sample stage) ⟨retained.geometric, retained.geometric_eq⟩
  exact compared.transport (Eq.refl _)
    (congrArg (fun label => (otherMesh.vertices.valueAt (entry.point time) lastMember label).name) reached.symm)

end Samples

namespace SignedSamples

/-- Every supported signed prefix identifies its actual fine vertex with the same retained original signed sample.

The source frame is read from the same retained coarse and fine endpoint
caches. Forward traversal uses its stationary initial label; reverse
traversal reads the original coarse move at its stored backward sheet.
Both branches then use the same arbitrary-prefix inverse comparison.
-/
public def equivalent_of_path
    (originalBank : EdgeBank mesh) (entry : Entry mesh.vertices) (member : entry ∈ originalBank.entries)
    (coordinates : Coordinates mesh entry) (reversed : Bool) (sheet : Fin degree.value)
    (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1)
    (retained : SignedSamples budget mesh originalBank entry member coordinates reversed sheet time inside)
    (fineBank : EdgeBank otherMesh)
    (anchorMember : entry.first ∈ otherMesh.vertices.coordinates)
    (firstMember : (signedKey entry reversed).1 ∈ otherMesh.vertices.coordinates)
    (lastMember : entry.signedPoint reversed time ∈ otherMesh.vertices.coordinates)
    (pathEdges : List PreparedBoxBoundary.Edge)
    (path : PathEndpoints Prod.fst Prod.snd pathEdges (signedKey entry reversed).1 (entry.signedPoint reversed time))
    (supported : ∀ key ∈ pathEdges, ∃ actual ∈ fineBank.entries, actual.key = key ∨ actual.key.swap = key)
    (contained : ∀ key ∈ pathEdges,
      (∃ parameter, (0 ≤ parameter ∧ parameter ≤ 1) ∧ key.1 = entry.signedPoint reversed parameter) ∧
      (∃ parameter, (0 ≤ parameter ∧ parameter ≤ 1) ∧ key.2 = entry.signedPoint reversed parameter))
    (sourceFrame : (otherMesh.vertices.cachedAt (signedKey entry reversed).1 firstMember).2.frame =
      (mesh.vertices.cachedAt (signedKey entry reversed).1 (entry.signedFirstMember reversed)).2.frame) :
    NamedEquivalent retained.value.name
      (otherMesh.vertices.valueAt (entry.signedPoint reversed time) lastMember
        ((Fin.Bijection.along (fun key => lookup key.1 key.2 fineBank.entries) pathEdges).forward sheet)).name := by
  let anchor := (mesh.vertices.cachedAt entry.first entry.firstMember).2
  cases reversed with
  | false =>
      let initial := Move.ofFrames otherMesh.atLeastTwo anchor.frame
        (otherMesh.vertices.cachedAt entry.first firstMember).2.frame anchor.separated (by
          intro label
          rewrite [Gaussian.Basic.sub_self, Gaussian.Norm.Basic.normSq_zero, anchor.bound label]
          exact budget.data.bound_positive)
      have stationary : ∀ (last : Frame anchor.original.1 degree), last = anchor.frame →
          ∀ moving : Move anchor.frame last, moving.targetIndex sheet = sheet := by
        intro last same moving
        cases same
        exact moving.stationary_targetIndex otherMesh.atLeastTwo sheet
      have incoming : initial.targetIndex sheet = sheet := stationary _ sourceFrame initial
      exact Samples.equivalent_of_path originalBank entry member coordinates sheet time inside retained fineBank
        anchorMember entry.first firstMember ⟨0, by constructor <;> decide, entry.point_zero.symm⟩
        lastMember pathEdges path supported contained initial sheet incoming
  | true =>
      let initial := Move.ofFrames otherMesh.atLeastTwo anchor.frame
        (otherMesh.vertices.cachedAt entry.last firstMember).2.frame anchor.separated entry.move.small
      have transported : ∀ (last : Frame (mesh.vertices.cachedAt entry.last entry.lastMember).2.original.1 degree),
          last = (mesh.vertices.cachedAt entry.last entry.lastMember).2.frame →
          ∀ moving : Move anchor.frame last,
          moving.targetIndex (entry.matching.backward sheet) =
            entry.move.targetIndex (entry.matching.backward sheet) := by
        intro last same moving
        cases same
        exact moving.targetIndex_eq otherMesh.atLeastTwo entry.move (entry.matching.backward sheet)
      have incoming : initial.targetIndex (entry.matching.backward sheet) = sheet :=
        (transported _ sourceFrame initial).trans
          ((entry.matching_forward (entry.matching.backward sheet)).symm.trans
            (entry.matching.forward_backward sheet))
      have positiveContained : ∀ key ∈ pathEdges,
          (∃ parameter, (0 ≤ parameter ∧ parameter ≤ 1) ∧ key.1 = entry.point parameter) ∧
          (∃ parameter, (0 ≤ parameter ∧ parameter ≤ 1) ∧ key.2 = entry.point parameter) := by
        intro key included
        constructor
        · rcases (contained key included).1 with ⟨parameter, unit, same⟩
          exact ⟨1 - parameter, orientedTime_inside true unit, same⟩
        · rcases (contained key included).2 with ⟨parameter, unit, same⟩
          exact ⟨1 - parameter, orientedTime_inside true unit, same⟩
      exact Samples.equivalent_of_path originalBank entry member coordinates (entry.matching.backward sheet)
        (1 - time) (orientedTime_inside true inside) retained fineBank anchorMember entry.last firstMember
        ⟨1, by constructor <;> decide, entry.point_one.symm⟩ lastMember pathEdges path supported positiveContained
        initial sheet incoming

end SignedSamples

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Entry
