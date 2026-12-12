module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Data.List.Map
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Caps
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedCapBoundary
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
public import Purelib.Integration.Path.ConjugateIncrementComparison
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
import Purelib.Polynomial.Geometry.Grid.CellBoundary
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.ReciprocalCapBilinearBounds
import Purelib.Topology.Polygon.Stokes
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedArcFamily
import Purelib.Curves.Hyperelliptic.Integration.PreparedConjugateParentCapReadback
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.PairedParentRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Tactic.Ring

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Integration

open Purelib.Polynomial

open Purelib.Curves.Hyperelliptic

open Purelib

public section

/-! Conjugate exterior-family comparison reuses the retained parent paths,
common stage and common depth, and keeps every endpoint chord. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.ConjugateArcFamily

open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian

open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential other : Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {regular : Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}

namespace PairedArcRequest
variable {prepared :
  SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.AllSurfacePreparation
  regular domains differential} {target : Fraction.Rational} {minimum stage depth : Nat}
  {box otherBox : Rational.Box}
  {sample : Cap.Primitives.Sample cap differential stage box}
  {otherSample : Cap.Primitives.Sample cap other stage otherBox}

variable {request : PairedArcFamily.PairedArcRequest prepared other target
  minimum}

/-- The endpoint chord of the original paired polynomial values with the first coordinate conjugated. -/
@[expose] def conjugateChordValue (occurrence :
  SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfaceOccurrence
  regular domains differential)
    (sample : Cap.Primitives.Sample cap differential stage box)
    (otherSample : Cap.Primitives.Sample cap other stage otherBox) : Gaussian :=
  Topology.Polygon.Stokes.edgeArea
    (Path.ConjugateIncrementComparison.conjugateFirst ⟨sample.primitive.value.eval occurrence.start⁻¹,
      otherSample.primitive.value.eval occurrence.start⁻¹⟩)
    (Path.ConjugateIncrementComparison.conjugateFirst ⟨sample.primitive.value.eval occurrence.finish⁻¹,
      otherSample.primitive.value.eval occurrence.finish⁻¹⟩)

/-- The literal original inverse-arc area of the paired polynomial values with first-coordinate conjugation. -/
@[expose] def conjugateArcValue (occurrence :
  SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfaceOccurrence
  regular domains differential)
    (sample : Cap.Primitives.Sample cap differential stage box)
    (otherSample : Cap.Primitives.Sample cap other stage otherBox) (depth : Nat) :
      Gaussian :=
  ReciprocalRadialGeometry.Bilinear.arcArea
    (fun point => Path.ConjugateIncrementComparison.conjugateFirst ⟨sample.primitive.value.eval point,
      otherSample.primitive.value.eval point⟩)
    depth occurrence.start occurrence.finish

/-- The full conjugate paired area of the original retained source increment path. -/
@[expose] def Entry.conjugateSourceArea (entry :
  PairedArcFamily.PairedArcRequest.Entry request sample otherSample depth) :
  Gaussian :=
  Path.PairedIncrementArea.area ((entry.compared.pairs.map Prod.fst).flatten.map
    Path.ConjugateIncrementComparison.conjugateFirst)

/-- The synchronized occurrence keeps its actual source path and endpoint
chord when compared with the inverse arc. -/
theorem Entry.conjugate_arc_accurate (entry :
  PairedArcFamily.PairedArcRequest.Entry request sample otherSample depth)
    (member : entry.plan ∈ request.plans) (later : request.index ≤ stage) :
    Gaussian.Norm.Basic.normSq
      ((Entry.conjugateSourceArea entry)
      + PairedArcRequest.conjugateChordValue
      entry.plan.occurrence sample otherSample -
      PairedArcRequest.conjugateArcValue
        entry.plan.occurrence sample otherSample depth) < request.allowance := by
  have indexLe := (PairedArcFamily.PairedArcPlan.le_maximum (fun plan =>
    plan.parents.index) member).trans (request.index_eq ▸ later)
  have bound := Integration.PreparedConjugateParentCapReadback.conjugate_arc_error entry.plan.occurrence entry.compared
    indexLe
  unfold Integration.PreparedConjugateParentCapReadback.ConjugateArcError at bound
  rw [entry.depth_eq] at bound
  change Gaussian.Norm.Basic.normSq
    ((Entry.conjugateSourceArea entry) -
    (PairedArcRequest.conjugateArcValue
      entry.plan.occurrence sample otherSample depth -
      PairedArcRequest.conjugateChordValue
        entry.plan.occurrence sample otherSample)) < request.allowance at bound
  have rearrange (a b c : Gaussian.Basic.Canonical) : a + b - c = a - (c - b) := by ring1
  rw [rearrange]
  exact bound

/-- The complete exterior occurrence family has one paid conjugate-arc
comparison, at the existing shared model stage and spatial depth. -/
theorem Evaluation.conjugate_arc_error (evaluated :
  PairedArcFamily.PairedArcRequest.Evaluation request sample otherSample
  depth)
    (later : request.index ≤ stage) :
    Gaussian.Norm.Basic.normSq (Gaussian.Norm.Sum.Basic.gaussianSum (evaluated.retained.map (fun entry =>
      (Entry.conjugateSourceArea entry)
      +
      PairedArcRequest.conjugateChordValue
        entry.plan.occurrence sample otherSample)) -
      Gaussian.Norm.Sum.Basic.gaussianSum (prepared.occurrences.map (fun occurrence =>
        PairedArcRequest.conjugateArcValue occurrence
        sample otherSample depth))) < target := by
  have bound := Gaussian.Norm.Sum.Bounds.normSq_sum_le
    (evaluated.retained.map (fun entry =>
      (Entry.conjugateSourceArea entry)
      +
      PairedArcRequest.conjugateChordValue
        entry.plan.occurrence sample otherSample -
      PairedArcRequest.conjugateArcValue
        entry.plan.occurrence sample otherSample depth)) request.allowance (by
        intro value member
        obtain ⟨entry, retained, rfl⟩ := Data.List.Map.mem_map.mp member
        exact
          ((Entry.conjugate_arc_accurate
          entry)
          (evaluated.plans_eq ▸ List.Map.mem_map_of_mem retained) later).le)
  have occurrences := (congrArg (List.map
    PairedArcFamily.PairedArcPlan.occurrence) evaluated.plans_eq).trans
    request.occurrences_eq
  have count : evaluated.retained.length = prepared.occurrences.length := by
    have h := congrArg List.length occurrences
    simpa only [List.Map.length_map] using h
  have arcs := congrArg (fun occurrences => Gaussian.Norm.Sum.Basic.gaussianSum (occurrences.map
    (fun occurrence => PairedArcRequest.conjugateArcValue
      occurrence sample otherSample depth))) occurrences
  rw [List.Map.map_map, List.Map.map_map] at arcs
  change Gaussian.Norm.Sum.Basic.gaussianSum (evaluated.retained.map (fun entry =>
    PairedArcRequest.conjugateArcValue
      entry.plan.occurrence sample otherSample depth)) = _ at arcs
  rw [List.Map.length_map, count, Gaussian.Norm.Sum.Basic.gaussianSum_map_sub, arcs] at bound
  exact bound.trans_lt request.paid

/-- The conjugate occurrence arc sum equals the literal forward inverse-arc sum on the exact original attachment words.
-/
theorem conjugate_attachment_arcs (attached :
  Caps.AllSurfacePreparation.CapAttachment prepared)
    (sample : Cap.Primitives.Sample cap differential stage box)
    (otherSample : Cap.Primitives.Sample cap other stage otherBox) (depth : Nat) :
    Gaussian.Norm.Sum.Basic.gaussianSum (prepared.occurrences.map (fun occurrence =>
      PairedArcRequest.conjugateArcValue occurrence
      sample otherSample depth)) =
      Geometry.Grid.CellBoundary.sumValues (fun word => Geometry.Grid.CellBoundary.sumValues (fun edge =>
        ReciprocalRadialGeometry.Bilinear.arcArea
        (fun point => Path.ConjugateIncrementComparison.conjugateFirst (Periods.ReciprocalCapBilinearBounds.pairedValue
          sample otherSample point)) depth
        (lifted.vertices.coordinate edge.start) (lifted.vertices.coordinate edge.finish)) word) attached.words := by
  rw [Geometry.Grid.CellBoundary.sumValues_flatten, attached.words_flatten, ← prepared.indexed_eq,
    List.Map.map_map]
  apply congrArg Gaussian.Norm.Sum.Basic.gaussianSum
  apply List.Map.map_congr_left
  intro occurrence _
  dsimp only [PairedArcRequest.conjugateArcValue,
    Function.comp_def]
  rw [occurrence.placement.start_eq, occurrence.placement.finish_eq]
  rfl

end PairedArcRequest
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.ConjugateArcFamily
