module
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OrderedBranchPairs
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Basic
import Purelib.Examples.Curves.Hyperelliptic.Periods.Computational
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Periods.FastPeriodEquivalence
import Purelib.Curves.Hyperelliptic.Periods.FastStandardCycles
import Purelib.Curves.Hyperelliptic.Periods.FastTaylorEquivalence
import Purelib.Integration.Periods.FastTaylorPrimitive
import Purelib.Curves.Hyperelliptic.Periods.PeriodCurves
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Periods.PeriodTheorem

/-!
# Regressions for fast certified Riemann period evaluation and equivalence

Verifies public-contract theorems, equivalence transport to `PeriodTheorem.Result`
and `riemann_period_theorem`, exact base-grid cycle walk identity with `PeriodPrograms.Prepared`,
and compiled acceptance/obstruction checks on `checkDirectPositivity` and `checkSubsegment`.
-/

namespace TestPurelib.Curves.Hyperelliptic.FastPeriods

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid
  (BasedBranchBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodPrograms (prepare)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Examples.Curves.Hyperelliptic.Periods.Computational
open Purelib.LinearAlgebra.Matrix (matrixOfFn)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Periods.FastPeriodEquivalence (fastOmega_equivalent_riemann_period_theorem)
open Purelib.Curves.Hyperelliptic.Periods.FastStandardCycles (BaseStandardCycles checkDirectPositivity)
open Purelib.Curves.Hyperelliptic.Periods.FastTaylorEquivalence
  (FastPeriodEquivalenceCert aWalk_eq_prepared anchor_coord_eq bWalk_eq_prepared castWalk
   invRoot_pair_identity)
open Purelib.Integration.Periods.FastTaylorPrimitive (checkSubsegment)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
  (MatrixEquivalent NamedMatrix ScalarTailSeparationCertificate normalize)
open Purelib.Curves.Hyperelliptic.Periods.PeriodTheorem (Result riemann_period_theorem)

/-- Public-contract check: `fastOmega_equivalent_riemann_period_theorem` transfers equivalence
directly to `PeriodTheorem.riemann_period_theorem`. -/
private def theoremTransferContract {genus : Nat}
    (curve : HyperellipticCurve genus)
    (fastA fastB : NamedMatrix genus)
    (hA : MatrixEquivalent fastA (riemann_period_theorem curve).periodData.aMatrix)
    (hB : MatrixEquivalent fastB (riemann_period_theorem curve).periodData.bMatrix)
    (fastInv : ScalarTailSeparationCertificate fastA) :
    MatrixEquivalent
      (normalize fastA fastB fastInv.toScaledInverseCertificate)
      (riemann_period_theorem curve).omega :=
  fastOmega_equivalent_riemann_period_theorem curve fastA fastB hA hB fastInv

/-- Public-contract check: `FastPeriodEquivalenceCert` yields both `omega_equiv` and
`omega_symmetric` for any `PeriodTheorem.Result`. -/
private def equivalenceCertContract {genus : Nat}
    {curve : HyperellipticCurve genus}
    {result : Result curve}
    (cert : FastPeriodEquivalenceCert result) (r c : Fin genus) :
    NamedEquivalent (cert.fastOmega r c).name (result.omega r c).name ×
      NamedEquivalent (cert.fastOmega r c).name (cert.fastOmega c r).name :=
  (cert.omega_equiv r c, cert.omega_symmetric r c)

/-- Public-contract check: `BaseStandardCycles` preserves exact A- and B-cycle walks of
`PeriodPrograms.prepare` on any `LiftedPuncturedGrid`. -/
private theorem cycleWalkIdentityContract {genus : Nat}
    {curve : HyperellipticCurve genus}
    {branches : BranchIsolation.Data curve}
    {higher : 1 < curve.polynomial.natDegree}
    {base : FramedPuncturedGrid curve branches higher}
    (lifted : LiftedPuncturedGrid base) (sheet : Fin 2) (index : Fin genus) :
    let bank := BasedBranchBank.build lifted
    let ordered := bank.ordered sheet
    let paired := OrderedBranchPairs.Ordered.paired ordered
    let prepared := prepare paired
    castWalk (anchor_coord_eq lifted sheet) (anchor_coord_eq lifted sheet)
      (prepared.aWalk index).closed.walk = (BaseStandardCycles.build base).aWalk index ∧
    castWalk (anchor_coord_eq lifted sheet) (anchor_coord_eq lifted sheet)
      (prepared.bWalk index).closed.walk = (BaseStandardCycles.build base).bWalk index :=
  ⟨aWalk_eq_prepared lifted sheet index, bWalk_eq_prepared lifted sheet index⟩

/-- Algebraic inverse-root pair identity smoke check. -/
private theorem algebraicPairIdentityCheck (q h1 h2 : Canonical) :
    (q * h1 * h2 + 1) * (h1 - h2) =
      h2 * (q * (h1 * h1) - 1) - h1 * (q * (h2 * h2) - 1) :=
  invRoot_pair_identity q h1 h2

/-- Compiled acceptance and obstruction checks on `checkDirectPositivity` and `checkSubsegment`:
accepts `Ω = [[i]]` at radius `1/16`, rejects `Ω = [[-i]]`, rejects radius `0`, and rejects
`delta = 9/16` in `checkSubsegment`. -/
public def compiledObstructionChecksPassed : Bool :=
  let acceptI := (checkDirectPositivity
    (matrixOfFn (n := 1) fun _ _ => (⟨0, 1⟩ : Canonical))
    (1 / 16)
    (vectorOfFn (n := 1) fun _ => (1 : Rational))).isSome
  let rejectNegI := (checkDirectPositivity
    (matrixOfFn (n := 1) fun _ _ => (⟨0, -1⟩ : Canonical))
    (1 / 16)
    (vectorOfFn (n := 1) fun _ => (1 : Rational))).isNone
  let rejectZeroRad := (checkDirectPositivity
    (matrixOfFn (n := 1) fun _ _ => (⟨0, 1⟩ : Canonical))
    0
    (vectorOfFn (n := 1) fun _ => (1 : Rational))).isNone
  let rejectLargeDelta := (checkSubsegment
    Purelib.Curves.Hyperelliptic.Periods.PeriodCurves.quarticCurve.polynomial
    ⟨2, 0⟩ ⟨3, 0⟩ (9 / 16)
    (Purelib.Polynomial.Dense.Basic.DensePolynomial.constant (0 : Canonical))
    ⟨1, 0⟩ ⟨1, 0⟩).isNone
  acceptI && rejectNegI && rejectZeroRad && rejectLargeDelta

/-- Compile-time accessibility check for all four concrete curve builders (`quartic`–`septic`). -/
public def allFourBuildersAccessible (_ : Unit := ()) : Bool :=
  allFourExamplesCertified ()

end TestPurelib.Curves.Hyperelliptic.FastPeriods
