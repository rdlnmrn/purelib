module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Inventory
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Coherent
import Purelib.LinearAlgebra.SpectralFlow.Clusters.CellFit
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Rectangle
import Purelib.LinearAlgebra.SpectralFlow.Clusters.Mesh
import Purelib.LinearAlgebra.SpectralFlow.Clusters.PathMesh
import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootCell
import Purelib.Tactic.QuotientFreeOmega
import TestPurelib.LinearAlgebra.Matrix.RootCellCheck
import Purelib.Polynomial.Power.Gaussian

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

/-- Locate the original tracked root and compare its characteristic slice with its pencil. -/
private def checkInterior {n : Nat} (piece : RawPiece n)
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRoots boxed)
    (root : FactorRoot boxed) (source : FactorRootCaches.Source roots root)
    (chain : Chain [piece]) (position : FactorRootCaches.PositionWith roots root source chain 0 1)
    (paidMesh separatedMesh : Option (PieceMeshes [piece])) (parameter : Name.Coherent.CoherentNamed)
    (rootComparison : Equivalence.NamedEquivalent parameter.name
      (FactorRootCaches.name roots root)) : IO Unit := by
  cases root with
  | linear _ _ _ => exact throw (IO.userError "expected a tracked root")
  | higher boxes degree observed index =>
    match position.2 with
    | .interior scan selectedScan location foundLocation =>
        let cache := prepareCoefficients location.piece
        let slice := prepareSpectralSlice cache 0
        let agreement := FactorRootCaches.higherLocationAgreement roots boxes degree observed index
          parameter.name rootComparison location
        let comparison := (slice.pencil_agrees parameter location.source agreement).compare 0 0 1 (by decide)
        let parameterComparison := agreement.compare 0 0 1 (by decide)
        let sample := location.source.sample 0
        exact do
          unless scan.attempt.spent == 1 && location.index.val == 0 do
            throw (IO.userError "unexpected interior scan or piece index")
          unless decide (sample.im = 0 ∧ location.piece.start ≤ sample.re ∧ sample.re ≤ location.piece.stop) do
            throw (IO.userError "retained real sample lies outside its original piece")
          let tracked := FactorRootCaches.higherRoot roots boxes degree observed index
          have ordered : piece.start ≤ piece.stop := by
            cases chain with
            | single order _ => exact order.le
          let cell : ParameterCell piece := ⟨piece.start, piece.stop, ordered, le_rfl, le_rfl⟩
          let originalIndex : Fin [piece].length := ⟨0, Nat.zero_lt_succ _⟩
          let meshes : PieceMeshes [piece] := .cons (.single cell) .nil
          let prepared := preparePathMeshes (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
            (by decide) 1 (by decide) (by constructor <;> decide +kernel) chain meshes
          RootCellCheck.check tracked position.1 prepared
          if let some narrowMesh := paidMesh then
            let narrowPrepared := preparePathMeshes (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
              (by decide) 1 (by decide) (by constructor <;> decide +kernel) chain narrowMesh
            let paid ← RootCellCheck.checkRootBoundary tracked position.1 narrowPrepared 3 none
            if paid then
              throw (IO.userError "fixed subdivided request unexpectedly paid its boundary")
            report "stage: fixed subdivided original-root cell retains unpaid left boundary"
          if let some candidateMesh := separatedMesh then
            let candidate := preparePathMeshes (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
              (by decide) 1 (by decide) (by constructor <;> decide +kernel) chain candidateMesh
            RootCellCheck.checkSeparatedRoot tracked position.1 candidate
            report "stage: original determinant root consumes both paid boundary exclusions"
          let mesh := meshes.atIndex location.index
          let classified := RootLocation.Classification.interior scan selectedScan location foundLocation
          let cellAttempt := prepareClassifiedRootCells tracked position.1 meshes 0 1 classified
          unless cellAttempt.spent tracked location.index mesh == 1 do
            throw (IO.userError "classification cell attempt lost its finite budget")
          match cellAttempt.location tracked location.index mesh with
          | none => throw (IO.userError "classified root did not locate in its original mesh")
          | some located =>
            let realSource := scan.source
            let sourceLocation := located.location tracked chain realSource.source realSource.agreement
              realSource.real realSource.sameReal location.index mesh
            let locationCell := located.locationCell tracked chain realSource.source realSource.agreement
              realSource.real realSource.sameReal location.index mesh
            have indexEq : location.index = originalIndex := by
              apply Fin.ext
              change location.index.val = 0
              have bound : location.index.val < 1 := location.index.isLt
              omega0
            have pieceEq : sourceLocation.piece = piece := by
              rw [located.piece_eq tracked chain realSource.source realSource.agreement
                realSource.real realSource.sameReal location.index mesh, indexEq]
              rfl
            have hermitian : CoefficientHermitian sourceLocation.piece := pieceEq.symm ▸ chain.headHermitian
            let boundary := prepareBoundary sourceLocation.piece hermitian locationCell 4
            match boundary.outcome with
            | .clear clear _ paid =>
              let cache := prepareCoefficients sourceLocation.piece
              let slice := prepareSpectralSlice cache (⟨4, 0⟩ : Canonical)
              have exclusion := located.boundary_slice_not_zero tracked chain realSource.source
                realSource.agreement realSource.real realSource.sameReal location.index mesh boundary clear paid
                cache slice
              let _ := exclusion
              report "stage: classified original root cell consumes boundary clearance"
            | .unresolved _ _ _ => report "stage: classified original root cell retains unpaid boundary variation"
            | .singular _ _ _ => report "stage: classified original root cell retains singular boundary anchor"
          let exhausted := attemptCellFit tracked originalIndex cell 0 0
          unless exhausted.spent == 0 && exhausted.fittingStage.isNone do
            throw (IO.userError "zero-budget cell fit did not retain exhaustion")
          let attempted := attemptCellFit tracked originalIndex cell 0 1
          unless attempted.spent == 1 do
            throw (IO.userError "cell fit did not retain its actual spent budget")
          match source with
          | none => throw (IO.userError "tracked root has no real source")
          | some realSource =>
            match attempted.location chain realSource.source realSource.agreement
                realSource.real realSource.sameReal with
            | none => throw (IO.userError "quadratic root box did not fit the original cell")
            | some (floor, fitted) =>
              unless floor == 0 && fitted.val.index.val == 0 do
                throw (IO.userError "cell fit changed the original stage or piece")
              report "stage: quadratic root cell fit retained original piece and zero-budget exhaustion"
              match selected : attempted.fittingStage with
              | none => throw (IO.userError "cell fit lost its selected stage")
              | some found =>
                let boundary := prepareBoundary piece chain.headHermitian cell 4
                match boundary.outcome with
                | .clear clear _ paid =>
                  let cache := prepareCoefficients piece
                  let slice := prepareSpectralSlice cache (⟨4, 0⟩ : Canonical)
                  have exclusion := attempted.fitted_slice_not_zero found selected chain realSource.source
                    realSource.agreement realSource.real realSource.sameReal boundary clear paid cache slice
                  let _ := exclusion
                  report "stage: fitted quadratic root has a clear characteristic boundary"
                | .unresolved _ _ _ => report "stage: fitted quadratic root retains unpaid boundary variation"
                | .singular _ _ _ => report "stage: fitted quadratic root retains singular boundary anchor"
          report s!"stage: retained interior piece={location.index.val} spent={scan.attempt.spent}"
          report s!"stage: original-parameter pencil indices={comparison.leftIndex},{comparison.rightIndex}"
          report s!"stage: parameter indices={parameterComparison.leftIndex},{parameterComparison.rightIndex}"
    | _ => exact throw (IO.userError "cached classification is not interior")

/-- Check the original tracked root's cached before-domain classification. -/
private def checkBefore {n : Nat} (piece : RawPiece n)
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRoots boxed)
    (root : FactorRoot boxed) (source : FactorRootCaches.Source roots root)
    (chain : Chain [piece]) (position : FactorRootCaches.PositionWith roots root source chain 0 1) : IO Unit := by
  cases root with
  | linear _ _ _ => exact throw (IO.userError "expected a tracked root")
  | higher _ _ _ _ =>
    match position.2 with
    | .before _ _ _ _ => exact report "stage: retained original root before piece"
    | _ => exact throw (IO.userError "cached classification is not before the piece")

/-- Execute the selected original quadratic admission with a zero classification budget. -/
@[noinline] public def run (input : Canonical) (locationOnly second matrix subdivided separated : Bool) : IO Unit := do
  report "stage: piece"
  let polynomial := Power.Gaussian.rootPolynomial input ⟨2, by decide⟩
  let piece : RawPiece 1 := ⟨1, 2, matrixOfFn fun _ _ => polynomial⟩
  let inventory := PieceDeterminantInventory.prepare piece
  match observed : inventory.isolation.result with
  | .zero _ => throw (IO.userError "determinant isolation returned zero")
  | .constant _ _ => throw (IO.userError "determinant isolation returned constant")
  | .positive preprocessing factors nonempty pairwise =>
    report "stage: determinant positive branch"
    let rootStream := CCL.Polynomial.Build.isolate inventory.polynomial
    match rootStream with
    | .zeroNumerator _ _ => throw (IO.userError "root stream returned zero")
    | .nonzero result =>
      report "stage: root stream isolated"
      let indices ← evaluate fun _ => CCL.Polynomial.Index.NonzeroResult.rootIndices result
      let selected := if second then indices.drop 1 else indices
      match selected with
      | [] => throw (IO.userError "root stream has no index")
      | originalIndex :: _ =>
        report "stage: selected original index"
        withValue (fun _ => CCL.Polynomial.Admission.ofResult result originalIndex) fun admission => do
          report "stage: original admission constructed"
          report "stage: locating original admission"
          let index := if matrix then
            let parameter := admission.channel
            let retained := admission.numericalResidual.2
            let source := retained.source
            let agreement := retained.equivalent
            let zero := (inventory.coherentDeterminant_agrees parameter source agreement).symm.trans admission.equation
            let cached := ⟨result, originalIndex, admission,
              Equivalence.NamedEquivalent.refl parameter.name⟩
            (inventory.locateCoherentSingularity observed parameter source agreement zero (some cached)).1
          else (inventory.locateAdmission observed admission).1
          unless index.factor.val == 0 && index.root.val == (if second then 1 else 0) do
            throw (IO.userError "unexpected original factor or root index")
          report s!"stage: location factor={index.factor.val} root={index.root.val}"
          if locationOnly then
            report "stage: location assertion passed"
          else
            match checkChain [piece] with
            | .error _ => throw (IO.userError "original chain validation failed")
            | .ok chain =>
              let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
              let prepared := QuadraticPosition.prepare roots index chain 2 0 0 0
              report "stage: zero-budget classification prepared"
              match prepared.positions.lookup index with
              | none => throw (IO.userError "located owner missing from cache")
              | some ⟨found, source, position⟩ =>
                let foundIndex := [index].get found.val
                let sameOwner := RootPositions.sameIndex foundIndex index
                let detail ← evaluate fun _ =>
                  payload (roots.get foundIndex.factor) foundIndex.factorRoot source chain position
                report s!"payload: owner={sameOwner} {detail}"
                let expected := if second then "source=same:true spent=some 0 classification=unresolved"
                  else "source=none spent=none classification=before"
                unless sameOwner && @decide _ (String.decEq detail expected) do
                  throw (IO.userError "unexpected quadratic owner or zero-budget classification")
                if matrix then
                  let sources := fun candidate : RootIndex factors =>
                    let family := roots.get candidate.factor
                    FactorRootCaches.sourceOfQuadratic family candidate.factorRoot
                      (FactorRootCaches.inspectQuadratic family candidate.factorRoot 2 0)
                  let parameter := admission.channel
                  let retained := admission.numericalResidual.2
                  let zero := (inventory.coherentDeterminant_agrees parameter retained.source
                    retained.equivalent).symm.trans admission.equation
                  let cached := ⟨result, originalIndex, admission,
                    Equivalence.NamedEquivalent.refl parameter.name⟩
                  let incomplete := inventory.classifyPositive preprocessing factors nonempty pairwise observed
                    chain 0 0 sources
                  let ⟨unresolvedReading, unresolvedIndex, unresolvedSource, unresolvedPosition⟩ :=
                    inventory.locateCoherentClassification observed parameter retained.source retained.equivalent
                      zero (some cached) incomplete
                  let unresolvedOwner := (RootIndex.enumerate factors).get unresolvedIndex.val
                  let unresolvedDetail ← evaluate fun _ =>
                    payload (roots.get unresolvedOwner.factor) unresolvedOwner.factorRoot unresolvedSource chain
                      unresolvedPosition
                  unless RootPositions.sameIndex unresolvedReading.1 index &&
                      @decide _ (String.decEq unresolvedDetail
                        "source=same:true spent=some 0 classification=unresolved") do
                    throw (IO.userError "located zero-budget classification changed")
                  report "stage: located zero-budget classification unresolved"
                  let complete := inventory.classifyPositive preprocessing factors nonempty pairwise observed
                    chain 0 1 sources
                  match original : RootIndex.enumerate factors with
                  | [negative, positive] =>
                    unless negative.factor.val == 0 && negative.root.val == 0 &&
                        positive.factor.val == 0 && positive.root.val == 1 do
                      throw (IO.userError "unexpected complete original root enumeration")
                    RootCellCheck.checkTrackedEvent piece inventory observed positive chain
                    RootCellCheck.checkFamily piece roots chain incomplete complete negative positive
                    report "stage: mesh family retained both original root owners"
                    match complete.lookup negative with
                    | none => throw (IO.userError "original owner missing from complete cache")
                    | some ⟨located, cachedSource, cachedPosition⟩ =>
                      let retained := (RootIndex.enumerate factors).get located.val
                      unless RootPositions.sameIndex retained negative do
                        throw (IO.userError "cached original owner changed")
                      checkBefore piece (roots.get retained.factor) retained.factorRoot cachedSource chain
                        cachedPosition
                    let ⟨reading, located, cachedSource, cachedPosition⟩ :=
                      inventory.locateCoherentClassification observed parameter retained.source retained.equivalent
                        zero (some cached) complete
                    unless RootPositions.sameIndex reading.1 positive do
                      throw (IO.userError "located classification has the wrong original owner")
                    let owner := (RootIndex.enumerate factors).get located.val
                    have rootComparison : Equivalence.NamedEquivalent parameter.name
                        (FactorRootCaches.name (roots.get owner.factor) owner.factorRoot) := by
                      change Equivalence.NamedEquivalent parameter.name
                        (FactorRootCaches.name (roots.get ((RootIndex.enumerate factors).get located.val).factor)
                          ((RootIndex.enumerate factors).get located.val).factorRoot)
                      rw [located.property]
                      exact reading.2
                    let narrowMesh : Option (PieceMeshes [piece]) := if subdivided then
                      some (.cons (.cons ⟨1, 11 / 8, by decide, le_rfl,
                        by change (11 / 8 : Data.Rat.Fraction.Rational) ≤ 2; decide⟩
                        (.cons ⟨11 / 8, 3 / 2, by decide,
                          by change (1 : Data.Rat.Fraction.Rational) ≤ 11 / 8; decide,
                          by change (3 / 2 : Data.Rat.Fraction.Rational) ≤ 2; decide⟩
                          (.single ⟨3 / 2, 2, by decide,
                            by change (1 : Data.Rat.Fraction.Rational) ≤ 3 / 2; decide, le_rfl⟩))) .nil)
                    else none
                    let candidateMesh : Option (PieceMeshes [piece]) := if separated then
                      some (.cons (.cons ⟨1, 45 / 32, by decide +kernel, le_rfl,
                        by change (45 / 32 : Data.Rat.Fraction.Rational) ≤ 2; decide +kernel⟩
                        (.cons ⟨45 / 32, 23 / 16, by decide +kernel,
                          by change (1 : Data.Rat.Fraction.Rational) ≤ 45 / 32; decide +kernel,
                          by change (23 / 16 : Data.Rat.Fraction.Rational) ≤ 2; decide +kernel⟩
                          (.single ⟨23 / 16, 2, by decide +kernel,
                            by change (1 : Data.Rat.Fraction.Rational) ≤ 23 / 16; decide +kernel, le_rfl⟩))) .nil)
                    else none
                    checkInterior piece (roots.get owner.factor) owner.factorRoot cachedSource chain
                      cachedPosition narrowMesh candidateMesh parameter rootComparison
                    report s!"stage: located classification factor={reading.1.factor.val} root={reading.1.root.val}"
                  | _ => throw (IO.userError "unexpected complete original root count")
                report "stage: quadratic classification assertion passed"

end TestPurelib.LinearAlgebra.Matrix.HermitianAdmission
