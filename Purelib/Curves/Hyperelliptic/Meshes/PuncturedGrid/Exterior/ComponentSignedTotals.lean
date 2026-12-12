module
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.PairedWitnessSigns
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ParentJoins
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularWitnesses
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapJoins
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceRequests
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.DifferentialParents
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.ComponentClosure
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ReciprocalAreaComparison
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Geometry.Path.Gaussian.IncrementArea
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.RegularWitnesses

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal

open Purelib.Curves

open Purelib.Geometry

open Purelib.Curves.Hyperelliptic

@[expose] public section

/-! Occurrence totals retain the single root sign of their whole component. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.ComponentSignedTotals.RegularWitnesses

open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {differential :
  Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {regular : Disk.RegularBounds.Data cap} {index depth : Nat} {box :
    Rational.Box}
  {sample : Cap.Primitives.Sample cap differential index box}

/-- A shared primitive witness on appended original parent banks restricts to the same primitive on each retained bank.
-/
theorem withPrimitive_append (value : InverseRootPolynomial.Polynomial)
    {first last : List (Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential)}
    {firstCovers : UniformReciprocalCover.ParentCovers first} {lastCovers :
      UniformReciprocalCover.ParentCovers last}
    {firstBank : Disk.ParentJoins.SideBank regular firstCovers} {lastBank :
      Disk.ParentJoins.SideBank regular lastCovers}
    {firstPaths lastPaths : List (List InverseRootPolynomial.Gaussian)}
    (left : Disk.RegularWitnesses sample depth firstBank
      firstPaths) (right : Disk.RegularWitnesses sample depth
      lastBank lastPaths)
    (shared : (left.append right).WithPrimitive value) : left.WithPrimitive value ∧ right.WithPrimitive value := by
  induction left with
  | nil => exact ⟨True.intro, shared⟩
  | cons head tail ih =>
      obtain ⟨leftShared, rightShared⟩ := ih shared.2
      exact ⟨⟨shared.1, leftShared⟩, rightShared⟩

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.ComponentSignedTotals.RegularWitnesses

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram
  (SurfaceOccurrence SurfacePreparation)

open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential other : Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {regular : Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {index depth readingIndex floor : Nat} {box : Rational.Box}
  {sample : Cap.Primitives.Sample cap differential index box}
  {shared : Face.PrimitiveData.FacePrimitiveBank differential index domains}
    {localTarget localArea : InverseRootPolynomial.Coordinate}

/-- Keep each occurrence's total readback while concatenating its parent
witnesses. A shared primitive then specializes all totals without reevaluation. -/
theorem
  SurfaceRequests.AllSurfacePreparation.SampledEntry.regular_total_witnesses
    (values : List (SurfaceRequests.AllSurfacePreparation.SampledEntry
      (regular := regular) sample shared depth readingIndex localTarget localArea floor))
    (degree : curve.polynomial.natDegree = 2 * genus + 2) :
    ∃ paths, ∃ witnesses : Disk.RegularWitnesses sample depth

        (SurfaceOccurrence.capSpine
        (values.map (fun value => value.entry.occurrence))).bank paths,
      ∀ primitive, witnesses.WithPrimitive primitive →
        values.map (fun value => value.evaluated.right.total) = values.map (fun value =>
          primitive.eval value.entry.occurrence.finish⁻¹ - primitive.eval value.entry.occurrence.start⁻¹) := open
            Data in by
  induction values with
  | nil => exact ⟨[], .nil, fun _ _ => rfl⟩
  | cons head tail ih =>
      obtain ⟨firstPaths, firstEq, ⟨firstWitnesses⟩⟩ := head.evaluated.regular_witnesses degree
      obtain ⟨lastPaths, lastWitnesses, lastTotals⟩ := ih
      refine ⟨firstPaths ++ lastPaths, firstWitnesses.append lastWitnesses, ?_⟩
      intro primitive sharedPrimitive
      obtain ⟨headShared, tailShared⟩ :=
        ComponentSignedTotals.RegularWitnesses.withPrimitive_append
        primitive firstWitnesses lastWitnesses sharedPrimitive
      obtain ⟨chain⟩ := head.entry.occurrence.compared.entered.cache.chain
      have headTotal := head.evaluated.right.total_eq.trans ((congrArg Data.Gaussian.Norm.Sum.Basic.gaussianSum
        firstEq).trans
        ((congrArg (fun paths => Data.Gaussian.Norm.Sum.Basic.gaussianSum paths.flatten) (firstWitnesses.paths_eq
          primitive headShared)).trans
          (head.entry.occurrence.cap.path.bank.regularPrimitivePaths_sum primitive depth chain.toDirectPathChain)))
      exact congrArg₂ List.cons headTotal (lastTotals primitive tailShared)

/-- Exact differential recasting of the original parent lists gives the shared primitive sign of the two retained
witnesses. -/
private def ComponentSignedTotals.ExteriorProgram.sign_of_parent_eq
    {otherDepth : Nat} {otherBox : Rational.Box}
    {otherSample : Cap.Primitives.Sample cap other index otherBox}
    {parents : List (Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential)}
    {otherParents : List (Integration.PreparedSubdivisionModelCore.CenteredEdge curve other)}
    (same : parents.map (Integration.PreparedEdgeRecasting.recastCenteredEdge other) = otherParents)
    {covers : UniformReciprocalCover.ParentCovers parents} {bank :
      Disk.ParentJoins.SideBank regular covers}
    {otherCovers : UniformReciprocalCover.ParentCovers otherParents} {otherBank :
      Disk.ParentJoins.SideBank regular otherCovers}
    {paths otherPaths : List (List InverseRootPolynomial.Gaussian)}
    (first : Disk.RegularWitnesses sample depth bank paths)
    (last : Disk.RegularWitnesses otherSample otherDepth
      otherBank otherPaths) :
    Disk.PairedWitnessSigns.PairedPrimitiveSign first.primitive
      last.primitive sample.primitive.value otherSample.primitive.value := by
  cases same
  exact Disk.PairedWitnessSigns.RegularWitnesses.recastSign first last

/-- Every retained occurrence total in both independently evaluated component
lists uses the same sheet bit, even across occurrence boundaries. -/
theorem
  SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation.paired_occurrence_totals
    {sheet : Fin 2}
    (first :
      SurfacePreparation
      regular domains (PeriodPrograms.ExteriorProgram.build lifted
      differential sheet))
    (last :
      SurfacePreparation
      regular domains (PeriodPrograms.ExteriorProgram.build lifted other
      sheet))
    {otherDepth otherReadingIndex otherFloor : Nat} {otherBox : Rational.Box}
    {otherSample : Cap.Primitives.Sample cap other index otherBox}
    {otherShared : Face.PrimitiveData.FacePrimitiveBank other index domains}
      {otherTarget otherArea : InverseRootPolynomial.Coordinate}
    (values : List (SurfaceRequests.AllSurfacePreparation.SampledEntry
      (regular := regular) sample shared depth readingIndex localTarget localArea floor))
    (otherValues : List (SurfaceRequests.AllSurfacePreparation.SampledEntry
      (regular := regular)
      otherSample otherShared otherDepth otherReadingIndex otherTarget otherArea otherFloor))
    (occurrences : values.map (fun value => value.entry.occurrence) = first.occurrences)
    (otherOccurrences : otherValues.map (fun value => value.entry.occurrence) = last.occurrences)
    (degree : curve.polynomial.natDegree = 2 * genus + 2) :
    ∃ flip : Bool,
      values.map (fun value => value.evaluated.right.total) = values.map (fun value =>
        (if flip then -sample.primitive.value else sample.primitive.value).eval value.entry.occurrence.finish⁻¹ -
        (if flip then -sample.primitive.value else sample.primitive.value).eval value.entry.occurrence.start⁻¹) ∧
      otherValues.map (fun value => value.evaluated.right.total) = otherValues.map (fun value =>
        (if flip then -otherSample.primitive.value else otherSample.primitive.value).eval
          value.entry.occurrence.finish⁻¹ -
        (if flip then -otherSample.primitive.value else otherSample.primitive.value).eval
          value.entry.occurrence.start⁻¹) := by
  obtain ⟨paths, witnesses, totals⟩ :=
    SurfaceRequests.AllSurfacePreparation.SampledEntry.regular_total_witnesses
    values degree
  obtain ⟨otherPaths, otherWitnesses, otherTotals⟩ :=
    SurfaceRequests.AllSurfacePreparation.SampledEntry.regular_total_witnesses
    otherValues degree
  have parents := first.build_parents_recast last
  rw [← occurrences, ← otherOccurrences] at parents
  let sign := ComponentSignedTotals.ExteriorProgram.sign_of_parent_eq
    parents witnesses otherWitnesses
  have firstLinks : Disk.ParentJoins.SideBank.Links
    (SurfaceOccurrence.capSpine
    (values.map (fun value => value.entry.occurrence))).bank := by
    rw [occurrences]
    exact
      (SurfacePreparation.JoinedCap.build
      first).links
  have lastLinks : Disk.ParentJoins.SideBank.Links
    (SurfaceOccurrence.capSpine
    (otherValues.map (fun value => value.entry.occurrence))).bank := by
    rw [otherOccurrences]
    exact
      (SurfacePreparation.JoinedCap.build
      last).links
  have firstTotal := totals witnesses.primitive (witnesses.shared firstLinks)
  have lastTotal := otherTotals otherWitnesses.primitive (otherWitnesses.shared lastLinks)
  have firstSigned := congrArg Prod.fst sign.signed
  have lastSigned := congrArg Prod.snd sign.signed
  change witnesses.primitive = _ at firstSigned
  change otherWitnesses.primitive = _ at lastSigned
  rw [firstSigned] at firstTotal
  rw [lastSigned] at lastTotal
  exact ⟨sign.flip, firstTotal, lastTotal⟩

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior
