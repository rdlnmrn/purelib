module

import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Spectrum
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Rectangle
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Variation
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Classification
import Purelib.LinearAlgebra.SpectralFlow.Clusters.CellCount
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Fibre
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Fibre.Overlap
import Purelib.LinearAlgebra.SpectralFlow.Clusters.LocalContinuation
import Purelib.LinearAlgebra.SpectralFlow.Clusters.TwoCell
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Mesh
import Purelib.LinearAlgebra.SpectralFlow.Clusters.PathMesh
import TestPurelib.LinearAlgebra.Matrix.PathMeshTransport
import TestPurelib.LinearAlgebra.Matrix.RootJoinCheck
import TestPurelib.LinearAlgebra.Matrix.RootCellCheck

import TestPurelib.LinearAlgebra.Matrix.HermitianAdmission.Harness
import TestPurelib.LinearAlgebra.Matrix.HermitianAdmission.Fibre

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

/-- A pair of colliding eigenvalues with one complementary eigenvalue outside the contour. -/
private def movingClusterPiece : RawPiece 3 := ⟨0, 1, matrixOfFn fun row column =>
  if row = column then
    if row.val = 0 then ⟨[1, 0]⟩ else if row.val = 1 then ⟨[-1, 0]⟩ else ⟨[4]⟩
  else ⟨[]⟩⟩

/-- A nonconstant scalar Hermitian path whose spectrum crosses zero. -/
private def movingScalarPiece : RawPiece 1 := ⟨0, 1, matrixOfFn fun _ _ => ⟨[1, 0]⟩⟩

/-- Continue a cluster over two adjacent cells of the original nonconstant scalar piece. -/
public def checkTwoCells : IO Unit := do
  match checkPiece movingScalarPiece with
  | .valid _ hermitian =>
    let first : ParameterCell movingScalarPiece :=
      ⟨0, 1 / 16, by decide +kernel, by decide +kernel, by decide +kernel⟩
    let second : ParameterCell movingScalarPiece :=
      ⟨1 / 16, 1 / 8, by decide +kernel, by decide +kernel, by decide +kernel⟩
    let prepared := prepareTwoCells (epsilon := 1) (by decide) 1 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) (hermitian := hermitian)
      (firstCell := first) (secondCell := second) (by rfl)
    have cover := prepared.covers (by decide) 1 (by decide) 1 (by decide)
      (by constructor <;> decide +kernel) (1 / 16) (by constructor <;> decide +kernel)
    let _ := cover
    unless (atParameter movingScalarPiece.entries ⟨first.lower, 0⟩).eval 0 !=
        (atParameter movingScalarPiece.entries ⟨second.upper, 0⟩).eval 0 do
      throw (IO.userError "two-cell endpoints did not retain different characteristic polynomials")
    match firstReading : prepared.first.outcome.counts, secondReading : prepared.second.outcome.counts with
    | some (a, b), some (c, d) =>
      have transported := prepared.counts_transport (by decide) 1 (by decide) 1 (by decide)
        (by constructor <;> decide +kernel) a b c d firstReading secondReading
      let _ := transported
      unless a == 1 && b == 1 && c == 1 && d == 1 do
        throw (IO.userError "two-cell continuation lost its weighted count")
    | _, _ => throw (IO.userError "two-cell fixed-budget counts remained unresolved")
    let classes := prepared.joinClasses (epsilon := 1) (left := -2) (right := 2)
      (by decide) 1 (by decide) 1 (by decide) (by constructor <;> decide +kernel)
    unless classes == some [OverlapClass.common] do
      throw (IO.userError "two-cell join lost its common original owner")
    let exhausted := prepareTwoCells (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) (hermitian := hermitian)
      (firstCell := first) (secondCell := second) (by rfl)
    unless exhausted.counts (by decide) 0 (by decide) 1 (by decide)
        (by constructor <;> decide +kernel) == none do
      throw (IO.userError "two-cell exhausted request produced a count")
    let unresolved := exhausted.joinClasses (epsilon := 1) (left := -2) (right := 2)
      (by decide) 0 (by decide) 1 (by decide) (by constructor <;> decide +kernel)
    unless unresolved == some [OverlapClass.unresolved] do
      throw (IO.userError "two-cell exhausted request lost its unresolved owner")
    report "stage: two adjacent cells retain their original join owner and weighted count"
  | _ => throw (IO.userError "two-cell Hermitian path validation failed")

/-- A nonconstant scalar piece whose entire domain has three small mesh cells. -/
private def meshScalarPiece : RawPiece 1 := ⟨0, 3 / 16, matrixOfFn fun _ _ => ⟨[1, 0]⟩⟩

/-- Exercise full-piece mesh preparation with resolved and exhausted requests. -/
public def checkMesh : IO Unit := do
  match checkPiece meshScalarPiece with
  | .valid _ hermitian =>
    let first : ParameterCell meshScalarPiece :=
      ⟨0, 1 / 16, by decide +kernel, by decide +kernel, by decide +kernel⟩
    let second : ParameterCell meshScalarPiece :=
      ⟨1 / 16, 1 / 8, by decide +kernel, by decide +kernel, by decide +kernel⟩
    let third : ParameterCell meshScalarPiece :=
      ⟨1 / 8, 3 / 16, by decide +kernel, by decide +kernel, by decide +kernel⟩
    let mesh : PieceCellMesh meshScalarPiece := .cons first (.cons second (.single third))
    let located := mesh.locate (1 / 8) (by constructor <;> decide +kernel)
    unless located.val.lower == 1 / 16 && located.val.upper == 1 / 8 do
      throw (IO.userError "mesh locator did not retain the first containing original cell")
    unless (atParameter meshScalarPiece.entries ⟨first.lower, 0⟩).eval 0 !=
        (atParameter meshScalarPiece.entries ⟨third.upper, 0⟩).eval 0 do
      throw (IO.userError "mesh endpoints did not retain different characteristic polynomials")
    let prepared := prepareMesh (epsilon := 1) (by decide) 1 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) (hermitian := hermitian) mesh
    unless prepared.counts (by decide) 1 (by decide) 1 (by decide)
        (by constructor <;> decide +kernel) == [some (1, 1), some (1, 1), some (1, 1)] do
      throw (IO.userError "mesh fixed-budget counts remained unresolved")
    RootCellCheck.checkPaid prepared located.val located.property.1
    unless prepared.joinClasses (epsilon := 1) (left := -2) (right := 2)
        (by decide) 1 (by decide) 1 (by decide) (by constructor <;> decide +kernel) ==
        [some [OverlapClass.common], some [OverlapClass.common]] do
      throw (IO.userError "mesh lost an original join owner")
    let exhausted := prepareMesh (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) (hermitian := hermitian) mesh
    unless exhausted.counts (by decide) 0 (by decide) 1 (by decide)
        (by constructor <;> decide +kernel) == [none, none, none] do
      throw (IO.userError "mesh exhausted request produced a count")
    unless exhausted.joinClasses (epsilon := 1) (left := -2) (right := 2)
        (by decide) 0 (by decide) 1 (by decide) (by constructor <;> decide +kernel) ==
        [some [OverlapClass.unresolved], some [OverlapClass.unresolved]] do
      throw (IO.userError "mesh exhausted request lost an unresolved owner")
    report "stage: full-piece mesh retains all cells, join owners and unresolved counts"
  | _ => throw (IO.userError "mesh Hermitian path validation failed")

/-- The first original piece of a nonconstant joined scalar path. -/
private def pathMeshFirst : RawPiece 1 := ⟨0, 1 / 16, matrixOfFn fun _ _ => ⟨[1, 0]⟩⟩

/-- The second original piece agrees at the join and has different coefficients. -/
private def pathMeshSecond : RawPiece 1 :=
  ⟨1 / 16, 1 / 8, matrixOfFn fun _ _ => ⟨[2, ⟨-(1 / 16), 0⟩]⟩⟩

/-- Exercise actual checked piece joins with resolved and exhausted cell attempts. -/
public def checkPathMesh : IO Unit := do
  let firstCell : ParameterCell pathMeshFirst :=
    ⟨0, 1 / 16, by decide +kernel, by decide +kernel, by decide +kernel⟩
  let secondCell : ParameterCell pathMeshSecond :=
    ⟨1 / 16, 1 / 8, by decide +kernel, by decide +kernel, by decide +kernel⟩
  let pieces := [pathMeshFirst, pathMeshSecond]
  let meshes : PieceMeshes pieces := .cons (.single firstCell) (.cons (.single secondCell) .nil)
  let location : Location pieces (3 / 32) := .later (.here (by decide +kernel) (by decide +kernel))
  let located := meshes.locate location
  unless located.val.lower == 1 / 16 && located.val.upper == 1 / 8 do
    throw (IO.userError "path mesh locator lost the original second-piece cell")
  match checkChain pieces with
  | .error _ => throw (IO.userError "path mesh original join did not validate")
  | .ok chain =>
    let prepared := preparePathMeshes (epsilon := 1) (by decide) 1 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) chain meshes
    unless prepared.counts (by decide) 1 (by decide) 1 (by decide)
        (by constructor <;> decide +kernel) == [[some (1, 1)], [some (1, 1)]] do
      throw (IO.userError "path mesh fixed-budget counts remained unresolved")
    RootJoinCheck.checkPaid prepared
    RootJoinCheck.checkEventZero prepared
    let joins := prepared.joins (by decide) 1 (by decide) 1 (by decide)
      (by constructor <;> decide +kernel) chain
    match joins with
    | [join] =>
      unless join.first.start == 0 && join.next.stop == 1 / 8 do
        throw (IO.userError "path mesh did not retain its original-piece join")
      unless join.ownerCounts (by decide) 1 (by decide) 1 (by decide)
          (by constructor <;> decide +kernel) == some (1, 1) do
        throw (IO.userError "path mesh lost an original join root owner")
      unless PathMeshTransport.joinMultiplicityPairs
          (by decide) 1 (by decide) 1 (by decide) (by constructor <;> decide +kernel) join == some [(1, 1)] do
        throw (IO.userError "path mesh did not transport the original join multiplicity")
    | _ => throw (IO.userError "path mesh did not retain exactly one original join")
    let exhausted := preparePathMeshes (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) chain meshes
    unless exhausted.counts (by decide) 0 (by decide) 1 (by decide)
        (by constructor <;> decide +kernel) == [[none], [none]] do
      throw (IO.userError "path mesh exhausted request produced counts")
    RootJoinCheck.checkExhausted chain exhausted rfl
    report "stage: original root join retains both exhausted cell preparations"
    match exhausted.joins (by decide) 0 (by decide) 1 (by decide)
        (by constructor <;> decide +kernel) chain with
    | [join] =>
      unless join.ownerCounts (by decide) 0 (by decide) 1 (by decide)
          (by constructor <;> decide +kernel) == some (1, 1) do
        throw (IO.userError "path mesh exhausted request lost an original join root owner")
      unless PathMeshTransport.joinMultiplicityPairs
          (by decide) 0 (by decide) 1 (by decide) (by constructor <;> decide +kernel) join == some [(1, 1)] do
        throw (IO.userError "path mesh exhausted request lost the cached join comparison")
    | _ => throw (IO.userError "path mesh exhausted request lost the original join")
    let unpaid := preparePathMeshes (epsilon := 1) (by decide) 1 (left := 0) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) chain meshes
    match unpaid.joins (by decide) 1 (by decide) 1 (by decide)
        (by constructor <;> decide +kernel) chain with
    | [join] =>
      unless PathMeshTransport.joinMultiplicityPairs
          (by decide) 1 (by decide) 1 (by decide) (by constructor <;> decide +kernel) join == none do
        throw (IO.userError "path mesh missing join spectrum did not remain unresolved")
    | _ => throw (IO.userError "path mesh unpaid request lost the original join")
    report "stage: checked piece path compares retained join roots and preserves a missing cache"

/-- Check two rectangle scans against the same original spectrum and root index. -/
private def checkCorridorOverlap {n : Nat} {piece : RawPiece n} {t : Data.Rat.Fraction.Rational}
    (spectrum : BoxSpectrum piece t) (firstBox secondBox : Geometry.Rational.Box) : IO Unit := do
  let firstScans := rectangleInventory spectrum firstBox 1
  let secondScans := rectangleInventory spectrum secondBox 1
  let first : OwnerFibre spectrum firstBox 1 := ⟨firstScans, rfl⟩
  let second : OwnerFibre spectrum secondBox 1 := ⟨secondScans, rfl⟩
  let inventory := overlapInventory first second
  have orderedOwners := overlapInventory_indices first second
  let _ := orderedOwners
  unless inventory.length == 1 && inventory.length == spectrum.indices.length do
    throw (IO.userError "overlap inventory lost an original owner")
  for entry in inventory do
    have covered := overlapInventory_covers_classified first second entry.index
    match reading : OverlapOwner.classify first second entry with
    | .common =>
      have samples := OverlapOwner.common_samples first second entry reading
      let _ := samples
      let _ := covered
    | .excluded => throw (IO.userError "overlap inventory excluded the inside owner")
    | .unresolved => throw (IO.userError "overlap inventory left the inside owner unresolved")
  let exhausted : OwnerFibre spectrum firstBox 0 := ⟨rectangleInventory spectrum firstBox 0, rfl⟩
  let unresolved := overlapInventory exhausted second
  unless unresolved.length == 1 &&
      unresolved.all (fun entry => OverlapOwner.classify exhausted second entry == .unresolved) do
    throw (IO.userError "overlap inventory lost the exhausted scan")
  for entry in unresolved do
    have status := OverlapOwner.classify_sound exhausted second entry
    let _ := status
  let outsideBox := spectralRectangle 2 3 1 (by decide) (by decide)
  let outside : OwnerFibre spectrum outsideBox 1 := ⟨rectangleInventory spectrum outsideBox 1, rfl⟩
  let excluded := overlapInventory first outside
  unless excluded.length == 1 && excluded.all (fun entry => OverlapOwner.classify first outside entry == .excluded) do
    throw (IO.userError "overlap inventory lost the outside scan")
  for entry in excluded do
    match reading : OverlapOwner.classify first outside entry with
    | .excluded =>
      have samples := OverlapOwner.excluded_samples first outside entry reading
      let _ := samples
    | _ => throw (IO.userError "excluded overlap owner lost its geometric witness")

/-- Check the original nonconstant scalar path in a small paid spectral corridor. -/
public def checkMovingCorridor : IO Unit := do
  match checkPiece movingScalarPiece with
  | .valid _ hermitian =>
    let cell : ParameterCell movingScalarPiece :=
      ⟨0, 1 / 16, by decide +kernel, by decide +kernel, by decide +kernel⟩
    checkCellFibres hermitian cell (left := -2) (right := 2) (by decide) 1 (by decide)
      (by constructor <;> decide +kernel) cell.upper ⟨cell.ordered, le_rfl⟩ 1 1 0 1
    checkCellFibres hermitian cell (left := -1) (right := 1) (by decide) 1 (by decide)
      (by constructor <;> decide +kernel) cell.upper ⟨cell.ordered, le_rfl⟩ 1 1 0 1
    let prepared := prepareCellCount (epsilon := 1) (by decide) 1 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel)
      (hermitian := hermitian) (cell := cell) cell.upper ⟨cell.ordered, le_rfl⟩
    match prepared.outcome with
    | .paid leftClear _ leftPaid _ rightClear _ rightPaid _ _ _ _ _ _ _ =>
      let rectangle := spectralRectangle (-2) 2 1 (by decide) (by decide)
      let parameters := parameterBox cell.lower cell.upper cell.ordered
      let sourceClearance := rectangleClearance (by decide : (-2 : Data.Rat.Fraction.Rational) ≤ 2) 1
        (by decide) prepared.leftBoundary.toBoundaryWitness leftClear leftPaid
        prepared.rightBoundary.toBoundaryWitness rightClear rightPaid
        cell.lower ⟨le_rfl, cell.ordered⟩
      let sourcePoint : Canonical := ⟨cell.lower, 0⟩
      let targetPoint : Canonical := ⟨cell.upper, 0⟩
      have sourceInside : parameters.Contains sourcePoint := ⟨le_rfl, cell.ordered, le_rfl, le_rfl⟩
      have targetInside : parameters.Contains targetPoint := ⟨cell.ordered, le_rfl, le_rfl, le_rfl⟩
      unless (atParameter movingScalarPiece.entries sourcePoint).eval 0 !=
          (atParameter movingScalarPiece.entries targetPoint).eval 0 do
        throw (IO.userError "moving corridor did not retain distinct characteristic specializations")
      if payment : normSq (targetPoint - sourcePoint) *
          characteristicVariation movingScalarPiece parameters rectangle < sourceClearance.bound then
        let targetClearance := characteristicClearance_of_close movingScalarPiece parameters rectangle
          (by constructor <;> decide +kernel) targetInside sourceInside sourceClearance payment
        have same := characteristicWinding_eq_of_close movingScalarPiece parameters rectangle
          (by constructor <;> decide +kernel) targetInside sourceInside sourceClearance payment
        unless decide (0 < targetClearance.bound) do
          throw (IO.userError "transported target clearance is not positive")
        let _ := same
        throw (IO.userError "fixed local variation request unexpectedly paid")
      else
        report "stage: distinct characteristic specializations retain unpaid local variation"
    | _ => throw (IO.userError "moving corridor lost its paid boundaries")
    checkCorridorOverlap (BoxSpectrum.prepare movingScalarPiece cell.upper)
      (spectralRectangle (-2) 2 1 (by decide) (by decide))
      (spectralRectangle (-1) 1 1 (by decide) (by decide))
  | _ => throw (IO.userError "moving scalar Hermitian path validation failed")

/-- Check that a cell attempt retains the actual unpaid left boundary. -/
private def checkUnpaidCell {n : Nat} {piece : RawPiece n} (hermitian : CoefficientHermitian piece)
    (cell : ParameterCell piece) {left right : Data.Rat.Fraction.Rational} (ordered : left ≤ right)
    (height : Data.Rat.Fraction.Rational) (heightPositive : 0 < height)
    (proper : (spectralRectangle left right height ordered heightPositive).Proper)
    (second : Data.Rat.Fraction.Rational) (inside : cell.lower ≤ second ∧ second ≤ cell.upper) : IO Unit := do
  let prepared := prepareCellCount (epsilon := 1) (by decide) 1 ordered height heightPositive proper
    (hermitian := hermitian) (cell := cell) second inside
  match prepared.outcome, prepared.leftBoundary.outcome with
  | .leftUnpaid _, .unresolved _ _ _ => report "stage: cell count retains the unpaid left boundary"
  | _, _ => throw (IO.userError "cell count did not retain the original unpaid boundary")

/-- Check the existing moving-cluster input without changing its finite request. -/
public def checkMovingCellCount : IO Unit := do
  match checkPiece movingClusterPiece with
  | .valid _ hermitian =>
    let cell : ParameterCell movingClusterPiece :=
      ⟨0, 1 / 16, by decide +kernel, by decide +kernel, by decide +kernel⟩
    checkUnpaidCell hermitian cell (left := -2) (right := 2) (by decide) 1 (by decide)
      (by constructor <;> decide +kernel) cell.upper ⟨cell.ordered, le_rfl⟩
  | _ => throw (IO.userError "moving-cluster Hermitian path validation failed")

/-- Attempt the actual moving-cluster contour comparison with a fixed cell and rectangle. -/
public def checkMovingCluster : IO Unit := do
  match checkPiece movingClusterPiece with
  | .valid _ hermitian =>
    let cell : ParameterCell movingClusterPiece :=
      ⟨0, 1 / 16, by decide +kernel, by decide +kernel, by decide +kernel⟩
    let left := prepareBoundary movingClusterPiece hermitian cell (-2)
    let right := prepareBoundary movingClusterPiece hermitian cell 2
    match left.outcome, right.outcome with
    | .clear leftClear _ leftPaid, .clear rightClear _ rightPaid =>
        let rectangle := spectralRectangle (-2) 2 1 (by decide) (by decide)
        let source := atParameter movingClusterPiece.entries ⟨cell.lower, 0⟩
        let target := atParameter movingClusterPiece.entries ⟨cell.upper, 0⟩
        have same := characteristicWinding_eq_on_cell (left := -2) (right := 2)
          (by decide) 1 (by decide) (by constructor <;> decide +kernel)
          left.toBoundaryWitness leftClear leftPaid right.toBoundaryWitness rightClear rightPaid
          (first := cell.lower) (second := cell.upper) ⟨le_rfl, cell.ordered⟩ ⟨cell.ordered, le_rfl⟩
        unless @decide _ (Int.decEq
            (Winding.Box.Basic.quadrupledBoxWinding source rectangle)
            (Winding.Box.Basic.quadrupledBoxWinding target rectangle)) do
          throw (IO.userError "moving-cluster contour readings disagree")
        let _ := same
        report "stage: moving-cluster contour readings agree with an outside eigenvalue"
    | .unresolved _ _ _, _ => report "stage: moving cluster has unresolved left boundary payment"
    | _, .unresolved _ _ _ => report "stage: moving cluster has unresolved right boundary payment"
    | _, _ => throw (IO.userError "moving-cluster boundary anchor is singular")
  | _ => throw (IO.userError "moving-cluster Hermitian path validation failed")

end TestPurelib.LinearAlgebra.Matrix.HermitianAdmission
