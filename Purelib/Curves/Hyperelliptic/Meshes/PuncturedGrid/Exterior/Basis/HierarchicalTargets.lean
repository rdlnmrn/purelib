module
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentIndices
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
public import Purelib.Integration.Budget.Path.Aggregation
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Arithmetic

open Purelib.Data.Rat.Fraction.Order
open Purelib.Curves
open Purelib.Data
open Purelib.Integration
open Purelib.Curves.Hyperelliptic

public section

/-! Two-level parent and occurrence tolerance targets computed from retained exterior geometry. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.HierarchicalRequest

open Purelib
open Purelib.Data.Rat
open Purelib.Approximation.InverseRootPolynomial (Coordinate)

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential : Differentials.Basic.Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {program : PeriodPrograms.ExteriorProgram lifted differential} {prepared :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation
    regular domains program}

namespace CommonBasisRequest

namespace Sampled

open Purelib.Integration.Budget.Path.Aggregation (aggregationTolerance aggregationTolerance_positive)
open Purelib.Data.Rat.Fraction.Compatibility

/-- A finite maximum pays every occurrence's squared-count magnitude loss. -/
@[expose] def componentMagnitude (prepared :
  SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation
  regular domains program) (parentBound : Coordinate) : Coordinate :=
  PairedFragmentBlocks.maximum (fun occurrence :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfaceOccurrence
    regular domains differential =>
    (occurrence.compared.entered.cache.parents.length : Coordinate)^2)
      prepared.occurrences * parentBound

/-- The geometry-based component magnitude is nonnegative whenever the parent magnitude is nonnegative. -/
theorem componentMagnitude_nonnegative {parentBound : Coordinate} (boundNN : 0 ≤
  parentBound) :
    0 ≤
      componentMagnitude
      prepared parentBound :=
  open Data.Rat in Fraction.Order.Arithmetic.mul_nonneg_direct
    (Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks.maximum_nonnegative _ _) boundNN

/-- The squared parent-count loss of each retained occurrence is bounded by the common component magnitude. -/
theorem occurrenceMagnitude_le (outer : Fin prepared.occurrences.length)
    {parentBound : Coordinate} (boundNN : 0 ≤ parentBound) :
    ((ParentIndices.occurrenceAt prepared.occurrences
      outer).compared.entered.cache.parents.length : Coordinate)^2 * parentBound ≤

        componentMagnitude
        prepared parentBound :=
  open Data.Rat in Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks.le_maximum _ (List.getElem_mem outer.isLt))
    boundNN

/-- Target for each occurrence, followed by the target for each of its parents.
Both depend only on the retained geometry, a magnitude bound and the request. -/
@[expose] def occurrenceTarget (prepared :
  SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation
  regular domains program) (parentBound requested : Coordinate) : Coordinate :=
  Budget.Path.Aggregation.aggregationTolerance prepared.occurrences.length
    (Sampled.componentMagnitude
    prepared parentBound) requested

/-- Compute the parentwise tolerance that pays the requested occurrence tolerance at its original parent count. -/
@[expose] def parentTarget (prepared :
  SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation
  regular domains program) (outer : Fin prepared.occurrences.length)
    (parentBound requested : Coordinate) : Coordinate :=
  Budget.Path.Aggregation.aggregationTolerance
    (ParentIndices.occurrenceAt prepared.occurrences
    outer).compared.entered.cache.parents.length
    parentBound
      (Sampled.occurrenceTarget
      prepared parentBound requested)

/-- A positive component request and nonnegative parent magnitude give a positive occurrence tolerance. -/
theorem occurrenceTarget_positive {parentBound requested : Coordinate}
    (boundNN : 0 ≤ parentBound) (positive : 0 < requested) :
    0 <
      Sampled.occurrenceTarget
      prepared parentBound requested :=
  Budget.Path.Aggregation.aggregationTolerance_positive _
    (componentMagnitude_nonnegative
    boundNN) positive

/-- The two-level request assigns a positive tolerance to every original occurrence parent. -/
theorem parentTarget_positive (outer : Fin prepared.occurrences.length) {parentBound requested :
  Coordinate}
    (boundNN : 0 ≤ parentBound) (positive : 0 < requested) :
    0 < Sampled.parentTarget
      prepared outer parentBound requested :=
  Budget.Path.Aggregation.aggregationTolerance_positive _ boundNN
    (occurrenceTarget_positive
    boundNN positive)

/-- Each computed parent tolerance is capped by one. -/
theorem parentTarget_le_one (outer : Fin prepared.occurrences.length) (parentBound requested :
  Coordinate) :
    Sampled.parentTarget
      prepared outer parentBound requested ≤ 1 :=
  Budget.Path.Aggregation.aggregationTolerance_le_one ..

end Sampled

end CommonBasisRequest

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.HierarchicalRequest

end
