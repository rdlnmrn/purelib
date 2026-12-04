module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Inventory
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Coherent
public import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Spectrum
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Rectangle
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Classification
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.CellCount
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Fibre
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.Fibre.Weight
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Fibre.Corridor

import TestPurelib.LinearAlgebra.Matrix.HermitianAdmission.Harness

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Rational.Geometric
open Purelib.LinearAlgebra.Matrix (matrixOfFn)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Polynomial
open Purelib.Polynomial.Clearance.Box.Boundary.Basic (BoundaryClearance)
open Purelib.RootIsolation
open Purelib.RootIsolation.Multiplicity
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.SpectralFlow.Clusters
open Purelib.Riemann.RootContinuation.CoherentRoot
open TestPurelib.LinearAlgebra.Matrix

universe u
open TestPurelib.LinearAlgebra.Matrix.HermitianAdmission

namespace TestPurelib.LinearAlgebra.Matrix.HermitianAdmission

/-- The constant zero matrix retains a double spectral root throughout the piece. -/
private def clusterPiece : RawPiece 2 := ⟨0, 1, matrixOfFn fun _ _ => ⟨[]⟩⟩

/-- The constant zero matrix is coefficientwise Hermitian. -/
private theorem clusterHermitian : CoefficientHermitian clusterPiece := by
  intro row column
  refine Purelib.Data.Fin.cases_induction ?_ (fun tail => ?_) row
  · refine Purelib.Data.Fin.cases_induction ?_ (fun tail => ?_) column
    · decide +kernel
    · refine Purelib.Data.Fin.cases_induction ?_ (fun tail => Fin.elim0 tail) tail
      decide +kernel
  · refine Purelib.Data.Fin.cases_induction ?_ (fun tail => Fin.elim0 tail) tail
    refine Purelib.Data.Fin.cases_induction ?_ (fun tail => ?_) column
    · decide +kernel
    · refine Purelib.Data.Fin.cases_induction ?_ (fun tail => Fin.elim0 tail) tail
      decide +kernel

/-- The fixed small cell used for the computed spectral-boundary payment. -/
private def clusterCell : ParameterCell clusterPiece :=
  ⟨0, 1 / 16, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The full piece is retained for the insufficient-payment regression. -/
private def wideClusterCell : ParameterCell clusterPiece :=
  ⟨0, 1, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Check original scan classifications and multiplicities from one retained slice. -/
private def checkSliceFibre {n : Nat} {piece : RawPiece n} {t : Data.Rat.Fraction.Rational}
    (hermitian : CoefficientHermitian piece) {spectrum : RationalSpectrum piece t}
    {target : Geometry.Rational.Box} {budget : Nat} (fibre : OwnerFibre spectrum target budget)
    (expectedInside expectedUnresolved expectedWeight : Nat) : IO Unit := do
  unless fibre.val.length == 1 && fibre.inside.length == expectedInside && fibre.outside.isEmpty &&
      fibre.unresolved.length == expectedUnresolved && fibre.insideWeight == expectedWeight do
    throw (IO.userError "slice fibre lost an original owner, scan status or multiplicity")
  have weighted := fibre.weighted
  match inside : fibre.inside with
  | [entry] =>
    have member : entry ∈ fibre.inside := by rw [inside]; exact List.Mem.head _
    have samples := fibre.inside_samples entry member
    have zero := OwnerFibre.inside_root_zero hermitian fibre entry member
    have covered := fibre.covers entry.1
    let _ := samples
    let _ := zero
    let _ := covered
  | _ => pure ()
  let _ := weighted

/-- Inspect both original-owner fibres of one paid cell without rebuilding their scans. -/
public def checkCellFibres {n : Nat} {piece : RawPiece n} (hermitian : CoefficientHermitian piece)
    (cell : ParameterCell piece) {left right : Data.Rat.Fraction.Rational} (ordered : left ≤ right)
    (height : Data.Rat.Fraction.Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    (second : Data.Rat.Fraction.Rational) (inside : cell.lower ≤ second ∧ second ≤ cell.upper)
    (budget expectedInside expectedUnresolved expectedWeight : Nat) : IO Unit := do
  let prepared := prepareCellCount (epsilon := 1) (by decide) budget ordered height heightPositive proper
    (hermitian := hermitian) (cell := cell) second inside
  let fibres := CellCountOutcome.ownerFibres (epsilon := 1) (budget := budget) (by decide) ordered height
    heightPositive proper prepared.leftBoundary prepared.rightBoundary second inside prepared.outcome
  match fibres with
  | some (firstFibre, ⟨_, secondFibre⟩) =>
    checkSliceFibre hermitian firstFibre expectedInside expectedUnresolved expectedWeight
    checkSliceFibre hermitian secondFibre expectedInside expectedUnresolved expectedWeight
    let firstClearance := CellCountOutcome.clearanceAt (epsilon := 1) (by decide) budget ordered height
      heightPositive proper prepared.leftBoundary prepared.rightBoundary second inside prepared.outcome
      cell.lower ⟨le_rfl, cell.ordered⟩
    let secondClearance := CellCountOutcome.clearanceAt (epsilon := 1) (by decide) budget ordered height
      heightPositive proper prepared.leftBoundary prepared.rightBoundary second inside prepared.outcome second inside
    have sameClearance := CellCountOutcome.clearanceAt_bound_eq (epsilon := 1) (by decide) budget ordered height
      heightPositive proper prepared.leftBoundary prepared.rightBoundary second inside prepared.outcome
      cell.lower second ⟨le_rfl, cell.ordered⟩ inside
    let _ := sameClearance
    unless firstClearance.isSome && secondClearance.isSome &&
        firstClearance.map BoundaryClearance.bound ==
          secondClearance.map BoundaryClearance.bound do
      throw (IO.userError "paid cell lost its common boundary clearance")
    match firstReading : firstFibre.inside, secondReading : secondFibre.inside with
    | firstEntry :: _, secondEntry :: _ =>
      have firstMember : firstEntry ∈ firstFibre.inside := by rw [firstReading]; exact List.Mem.head _
      have secondMember : secondEntry ∈ secondFibre.inside := by rw [secondReading]; exact List.Mem.head _
      have bound := firstFibre.inside_pair_bound secondFibre firstEntry firstMember secondEntry secondMember
      let _ := bound
    | _, _ => pure ()
    let counts := CellCountOutcome.counts (epsilon := 1) (by decide) budget ordered height heightPositive proper
      prepared.leftBoundary prepared.rightBoundary second inside prepared.outcome
    match reading : counts with
    | none => pure ()
    | some (first, last) =>
      have comparison := CellCountOutcome.counts_eq_insideWeights (epsilon := 1) (budget := budget) (by decide)
        ordered height heightPositive proper prepared.leftBoundary prepared.rightBoundary second inside
        prepared.outcome first last reading
      have clearance := CellCountOutcome.clearanceAt_of_counts (epsilon := 1) (by decide) budget ordered height
        heightPositive proper prepared.leftBoundary prepared.rightBoundary second inside prepared.outcome first last
        reading second inside
      let _ := clearance
      let _ := comparison
    let expectedCounts := if expectedUnresolved == 0 then some (firstFibre.insideWeight, secondFibre.insideWeight)
      else none
    unless counts == expectedCounts do
      throw (IO.userError "cell counts disagree with the actual retained fibre weights")
  | none => throw (IO.userError "paid cell lost an original slice fibre")

/-- Inspect an outside original owner and its cached separated stage. -/
private def checkOutsideFibre {n : Nat} {piece : RawPiece n} {t : Data.Rat.Fraction.Rational}
    (spectrum : RationalSpectrum piece t) (target : Geometry.Rational.Box) : IO Unit := do
  let scans := rectangleInventory spectrum target 1
  let fibre : OwnerFibre spectrum target 1 := ⟨scans, rfl⟩
  unless fibre.val.length == 1 && fibre.inside.isEmpty && fibre.outside.length == 1 &&
      fibre.unresolved.isEmpty && fibre.insideWeight == 0 do
    throw (IO.userError "outside fibre lost its original separated owner")
  match outside : fibre.outside with
  | [entry] =>
    have member : entry ∈ fibre.outside := by rw [outside]; exact List.Mem.head _
    have samples := fibre.outside_samples entry member
    let _ := samples
  | _ => throw (IO.userError "outside fibre did not retain one owner")

/-- Check resolved and exhausted original-owner fibres on the double-root cell. -/
public def checkCellFibreExample : IO Unit := do
  checkCellFibres clusterHermitian clusterCell (left := -2) (right := 2) (by decide) 1 (by decide)
    (by constructor <;> decide +kernel) clusterCell.upper ⟨clusterCell.ordered, le_rfl⟩ 1 1 0 2
  checkCellFibres clusterHermitian clusterCell (left := -2) (right := 2) (by decide) 1 (by decide)
    (by constructor <;> decide +kernel) clusterCell.upper ⟨clusterCell.ordered, le_rfl⟩ 0 0 1 0
  checkOutsideFibre (RationalSpectrum.prepare clusterPiece clusterCell.lower)
    (spectralRectangle 2 4 1 (by decide) (by decide))
  report "stage: paid cell fibres retain original owners and unresolved scans"

end TestPurelib.LinearAlgebra.Matrix.HermitianAdmission
