module

import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives
import Purelib.Data.Vector.Dependent
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentPlans
import Init.Prelude
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceComparison

section

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives

open Purelib.Data.Vector

open Purelib.Curves.Hyperelliptic.Integration

@[expose] public section

/-! Materialize numerical inputs once on the retained anchor and basis covers.
Later common-parent readings, source paths and traces share this bank. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonNumericalBank

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover (ParentCovers)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives (PrimitiveCells SourcePrimitive)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentPlans (NumericalBank)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations (BasisParentSourceCovers)

variable {genus : Nat} {curve : Purelib.Curves.Hyperelliptic.Basic.HyperellipticCurve genus} {differential :
  Purelib.Curves.Hyperelliptic.Differentials.Basic.Differential genus}

/-- Acquire all original anchor and basis primitive inputs once at the supplied polynomial stage.

The dependent bank preserves each parent's actual covers and cached basis source primitives. -/
def NumericalBank.build (index : Nat) : {parents : List (PreparedSubdivisionModelCore.CenteredEdge curve differential)}
  →
    (anchors : UniformReciprocalCover.ParentCovers parents) → (sources : SourceLocations.BasisParentSourceCovers
      parents) → CommonParentPlans.NumericalBank index anchors sources
  | _, .nil, _ => PUnit.unit
  | _, .cons _ _ cover tail, sources =>
      let head := sources.head
      let cells := DependentVector.ofFn fun row => PrimitiveCells.build index (head.get row).cover.cells
      let originals := DependentVector.ofFn fun row => SourcePrimitive.build (head.get row).data index
      (⟨PrimitiveCells.build index cover.cells, cells, originals⟩, build index tail sources.tail)

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonNumericalBank

end

section

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis
open Purelib.Curves
open Purelib
open Purelib.Curves.Hyperelliptic

public section

/-! Retained exterior anchor covers, recast basis covers, and numerical input banks. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Preparation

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

/-- The original exterior anchor covers and recast covers for every basis differential.

The anchor identity binds the common parent bank to the retained surface preparation. -/
structure CommonBasisPreparation (prepared :
  SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation
  regular domains program) where
  /-- The retained covers of the original program's anchor-differential parents. -/ anchors :
    Charts.Reciprocal.UniformReciprocalCover.ParentCovers program.cache.parents
  /-- The anchor covers are exactly those of the original surface preparation. -/ anchors_eq : anchors =
    prepared.sourceCovers
  /-- The recast original parent covers for every standard basis differential. -/ sources :
    SourceLocations.BasisParentSourceCovers program.cache.parents

constructive_injectivity CommonBasisPreparation

namespace CommonBasisPreparation

/-- Construct all basis source covers by recasting the original exterior program cache. -/
@[expose] def build (prepared :
  SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation
  regular domains program) : CommonBasisPreparation
  prepared :=
  ⟨prepared.sourceCovers, rfl,
    Data.Vector.DependentVector.ofFn fun row => prepared.otherSourceCovers (Periods.PeriodMatrix.standardDifferential
      row)⟩

/-- Retain these numerical values across every common-parent acquisition
and every coefficient vector evaluated at the selected index. -/
@[expose] def Inputs (retained : CommonBasisPreparation
  prepared) (index : Nat) :=
  CommonParentPlans.NumericalBank index retained.anchors retained.sources

/-- Acquire the numerical bank at the supplied stage for these exact retained anchor and basis covers. -/
@[expose] def inputs (retained : CommonBasisPreparation
  prepared) (index : Nat) : retained.Inputs index :=
  CommonNumericalBank.NumericalBank.build index retained.anchors
    retained.sources

end CommonBasisPreparation

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Preparation

end

end
