module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Integration.Energy.Prepared
import Purelib.LinearAlgebra.Gaussian.Energy

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.RawRequest
public import Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.RawSamples
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Data.Vector.Dependent
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.NewtonCombinedPeriodArea
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonProtectedObservations
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.Topology.NewtonObservationSurfaceLower
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Complement.RawCoercivity
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.FineAreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.PrimitiveComparison
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.AreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.FineAreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.NewtonRawPeriodSamples
import Purelib.Roots.Newton.NewtonPathBudget
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyBudget
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRawEnergyGrid
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.PrimitiveSewing

public section

/-! Acquire the numerical and reciprocal polynomial banks at any certified
later stage, then construct the complete regular raw sample package. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.RawAcquisition

open Purelib.Curves
open Purelib.Data.Rat
open Purelib
open Purelib.Curves.Hyperelliptic

open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {bank :
    PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank lifted} {sheet : Fin 2}
  {ordered : PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank.Ordered bank sheet}
    {paired : PuncturedGrid.OrderedBranchPairs.Ordered.Paired ordered}
  (prepared : PuncturedGrid.Paired.PeriodPrograms.Prepared paired)
  (observations : RootContinuation.NewtonProtectedObservations.ProtectedObservations base.bank.toBranchCellBank)
  (preparation : RootContinuation.NewtonPuncturedGrid.BranchCellBank.NewtonPreparation base.bank.toBranchCellBank)
    (radius : Fraction.Rational)
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  (regular : Charts.Reciprocal.Disk.RegularBounds.Data cap)

variable {newSheet : Fin 2} {floor : Nat}
  (raw : RawRequest.RegularRawRequest prepared observations preparation radius
    regular newSheet floor)

/-- Retain the complete regular raw samples and the numerical banks they consume at one stage.

The polynomial bank and primitive cache are stored together with the sample package indexed by those exact banks. -/
structure RegularRawAcquisition (stage : Nat) (first : Fin genus) where
  /-- The reciprocal basis polynomials acquired at the retained stage on the original collar box. -/ polynomials :
    PuncturedGrid.Exterior.CapBasisEnergy.RegularBasisPolynomials cap stage collar.box
  /-- The primitive numerical bank on the original retained raw grid domains at that same stage. -/ cache :
    PuncturedGrid.RegularDomainMeshes.RegularMeshes.Numerics raw.grid.domains stage
  /-- The regular raw sample package built from these exact acquired polynomial and primitive banks. -/ samples :
    RawSamples.RegularRawSamples prepared observations preparation radius regular
    raw polynomials cache first

constructive_injectivity RegularRawAcquisition

namespace RegularRawAcquisition

/-- Acquire both numerical banks at a certified later stage and construct the original regular raw sample package.

The degree equality selects the regular even-degree case; all sample certificates retain these same acquired banks. -/
@[expose] def build (stage : Nat) (first : Fin genus) (degree : curve.polynomial.natDegree = 2 * genus + 2)
    (later : raw.index ≤ stage) : RegularRawAcquisition prepared
      observations preparation radius regular raw stage first :=
  let polynomials : PuncturedGrid.Exterior.CapBasisEnergy.RegularBasisPolynomials cap stage
    collar.box := Data.Vector.DependentVector.ofFn fun row =>
    Charts.Reciprocal.Cap.Primitives.Sample.build cap (Periods.PeriodMatrix.standardDifferential row)
      stage collar.box
  let cache : PuncturedGrid.RegularDomainMeshes.RegularMeshes.Numerics raw.grid.domains stage :=
    Data.Vector.DependentVector.ofFn fun row =>
    PuncturedGrid.Face.PrimitiveData.FacePrimitiveBank.build
      (Periods.PeriodMatrix.standardDifferential row) stage raw.grid.domains
  let samples := RawSamples.RegularRawSamples.build prepared observations
    preparation radius regular raw polynomials cache first degree later
  ⟨polynomials, cache, samples⟩

variable {prepared observations preparation radius regular raw} {stage : Nat} {first : Fin genus}

/-- The acquired finite samples have the positive homogeneous observation margin. -/
theorem raw_lower (acquired : RegularRawAcquisition prepared
  observations preparation radius regular raw stage first)
    (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) (later : raw.index ≤ stage)
    (degree : curve.polynomial.natDegree = 2 * genus + 2) :
    let values := fun basis => PuncturedGrid.CanonicalEdgeValues.edgeValuation raw.grid.lifted.mesh
      (acquired.samples.period.triangles.get basis).values
    let aMatrix := Periods.NewtonCombinedPeriodArea.resplitPeriodMatrix prepared
      raw.grid.allocated.family.single.grid.shrunk.included raw.grid.lifted.edges raw.grid.lifted.vertices newSheet
      values false
    let bMatrix := Periods.NewtonCombinedPeriodArea.resplitPeriodMatrix prepared
      raw.grid.allocated.family.single.grid.shrunk.included raw.grid.lifted.edges raw.grid.lifted.vertices newSheet
      values true
    Topology.NewtonObservationSurfaceLower.surfaceLowerConstant observations *
      Readings.PreparedObservationCoercivity.coefficientNormSq coefficients ≤
      LinearAlgebra.Gaussian.Energy.unnormalizedEnergyForm coefficients aMatrix bMatrix :=
  RawSamples.RegularRawSamples.remaining_regular_raw_lower
    acquired.samples coefficients later degree Integration.Energy.Prepared.canonicalSurfaceFace

end RegularRawAcquisition
end Purelib.Curves.Hyperelliptic.Meshes.Newton.Regular.RawAcquisition
