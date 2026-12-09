module

import TestPurelib.LinearAlgebra.Matrix.HermitianInertia.Basic
import TestPurelib.LinearAlgebra.Matrix.HermitianInertia.Paths

import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Congruence
import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootCell
import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootIncidence
import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm.Reality
import Purelib.LinearAlgebra.Matrix.Hermitian.Gram
import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity
import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity.Reduction
import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity.Determinant
import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Kernel
import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Inverse
import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Gap
import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Perturbation
import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Shift
import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Endpoint
import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Prepare
import Purelib.LinearAlgebra.Matrix.Hermitian.Path.Inventory
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Specialization
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Reality
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Roots
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Clearance
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Realization
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Readback
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Ownership
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Selection
-- This regression reduces the original ordered RootIndex.enumerate body.
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Coverage
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Coherent
import Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.Spectrum
import Purelib.RootIsolation.Subdivision.WindingOne
import Purelib.NumberTheory.SquareClass.Gaussian.Nonsquare
import TestPurelib.RootIsolation.Power
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.GaussianColumn
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Components.Projection
import Purelib.Approximation.Gaussian.Geometric.Comparison
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Polynomial.Dense.Gaussian.Roots.Certificate
import Purelib.Polynomial.Power.Gaussian.Squarefree
import Purelib.Polynomial.Clearance.Box.Line.Bezout
import Purelib.Polynomial.Clearance.Box.Boundary.Lines
import Purelib.Polynomial.Dense.Rational.Bezout.GCD
import Purelib.Polynomial.Dense.Gaussian.Path.Axis
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Constant
import Purelib.Geometry.Rational.Box.Point
import Purelib.Tactic.Ring
import Purelib.Algebra.FiniteSum.Fin

/-! Spectral cluster tracking, boundary clearance, and path-mesh transport regressions. -/

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Gaussian
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Path
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition
open Purelib.Polynomial.Dense.Gaussian.Squarefree
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Context.Basic (PositiveContext)
open Purelib.Approximation
open Purelib.Approximation.Rational.Geometric
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.RootIsolation
open Purelib.RootIsolation.Multiplicity
open Purelib.Riemann
open Purelib.Riemann.RootContinuation.CoherentRoot (PointComparison PointSeparation)
open Purelib.Data.Gaussian.Components
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open TestPurelib.RootIsolation.Power (squarePolynomial ambient powerInput squareInitial)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.LinearAlgebra.Matrix.Inverse.Scaled
open Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic (ScaledInverse)
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector)
open Purelib.Polynomial.Approximation.Gaussian.Localization
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

namespace TestPurelib.LinearAlgebra.Matrix.HermitianInertia

private def nondiagonalDeterminantInventory := PieceDeterminantInventory.prepare nondiagonalFirst

example : nondiagonalDeterminantInventory.polynomial.eval ⟨0, 0⟩ = -1 := by decide +kernel

example (t : Rational) : nondiagonalDeterminantInventory.polynomial.eval ⟨t, 0⟩ =
    scalarDeterminant 2 (nondiagonalFirst.eval t) := nondiagonalDeterminantInventory.eval t

/-- The determinant of the original one-dimensional piece produces a positive isolation. -/
example : (match (PieceDeterminantInventory.prepare firstPiece).isolation.result with
    | .positive _ _ _ _ => true
    | _ => false) = true := by decide +kernel

/-- A zero matrix piece retains the isolator's identically-zero outcome. -/
example : (match (PieceDeterminantInventory.prepare mismatchedPiece).isolation.result with
    | .zero _ => true
    | _ => false) = true := by decide +kernel

/-- Observe whether an actual retained position is an exact root on the checked path. -/
private def exactInsidePosition {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (roots : Characteristic.FactorRoots boxed)
    (root : Characteristic.FactorRoot boxed) (source : FactorRootCaches.Source roots root)
    (chain : Chain (piece :: tail)) (position : FactorRootCaches.PositionWith roots root source chain 0 0) : Bool := by
  cases root with
  | linear exactRoot degree observed =>
    exact match position.down with | .inside _ _ _ _ => true | _ => false
  | higher boxes degree observed index => exact false

/-- Read the first original index's already retained classification, when present. -/
private def firstInsidePosition {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {roots : FactorRootCaches factors}
    {chain : Chain (piece :: tail)} :
    {indices : List (Characteristic.RootIndex factors)} → RootPositions roots chain 0 0 indices → Bool
  | [], .nil => false
  | _ :: _, .cons (head := head) source position _ =>
    exactInsidePosition (roots.get head.factor) head.factorRoot source chain position

/-- Read the first retained classification from the actual determinant isolation. -/
private def firstPieceCachedInside : Bool :=
  match checkChain [firstPiece, secondPiece] with
  | .error _ => false
  | .ok chain =>
    let inventory := PieceDeterminantInventory.prepare firstPiece
    match observed : inventory.isolation.result with
    | .positive preprocessing factors nonempty pairwise =>
      let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
      let positions := inventory.classifyPositive preprocessing factors nonempty pairwise observed chain 0 0
        (fun index => FactorRootCaches.noSource (roots.get index.factor) index.factorRoot)
      firstInsidePosition positions
    | _ => false

example : firstPieceCachedInside = true := by decide +kernel

/-- An available real source reaches the same tracked owner's interior scan. -/
example {boxed : FTA.Multiplicity.Basic.BoxFactor} (roots : Characteristic.FactorRoots boxed)
    (boxes : FTA.Squarefree.BoxResult boxed.entry.part.polynomial)
    (degree : 2 ≤ boxed.entry.part.polynomial.natDegree) (observed : boxed.result = .higher boxes degree)
    (index : Fin boxed.entry.part.polynomial.natDegree)
    (source : RootLocation.RealSource (FactorRootCaches.higherRoot roots boxes degree observed index)) :
    (FactorRootCaches.positionWith roots (.higher boxes degree observed index) (some source)
      secondOnlyChain 0 0).1.interior.isSome = true := rfl

/-- Every original index is found in a retained complete enumeration. -/
example {factors : List FTA.Multiplicity.Basic.BoxFactor} {roots : FactorRootCaches factors}
    (positions : RootPositions roots nondiagonalChain 0 0 (Characteristic.RootIndex.enumerate factors))
    (wanted : Characteristic.RootIndex factors) : (positions.lookup wanted).isSome = true :=
  positions.lookup_enumerate_isSome wanted

/-- The original one-dimensional quadratic matrix path on the requested interval. -/
private def quadraticDeterminantPiece : RawPiece 1 :=
  ⟨1, 2, matrixOfFn fun _ _ => squarePolynomial⟩

/-- The actual quadratic piece and its original determinant isolation. -/
private def quadraticDeterminantInventory := PieceDeterminantInventory.prepare quadraticDeterminantPiece

/-- The determinant inventory of the original linear matrix piece. -/
private def linearDeterminantInventory := PieceDeterminantInventory.prepare firstPiece

set_option genInjectivity false in
/-- The actual positive isolation branch of the original linear matrix piece. -/
private structure LinearDeterminantPositive where
  /-- Original multiplicity preprocessing. -/
  preprocessing : Compute.PositivePreprocessing linearDeterminantInventory.polynomial
  /-- Original returned factor list. -/
  factors : List FTA.Multiplicity.Basic.BoxFactor
  /-- The returned list is nonempty. -/
  nonempty : factors ≠ []
  /-- Its original factors are pairwise coprime. -/
  pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
    (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)
  /-- The actual isolation returned this branch. -/
  observed : linearDeterminantInventory.isolation.result = .positive preprocessing factors nonempty pairwise

/-- Extract the positive branch from the computed linear determinant isolation. -/
private def linearDeterminantPositive : LinearDeterminantPositive := by
  cases observed : linearDeterminantInventory.isolation.result with
  | zero zero =>
    have nonzero : linearDeterminantInventory.polynomial.isZero = false := by decide +kernel
    rw [nonzero] at zero
    cases zero
  | constant _ degree =>
    have actual : linearDeterminantInventory.polynomial.natDegree = 1 := by decide +kernel
    rw [degree] at actual
    cases actual
  | positive preprocessing factors nonempty pairwise =>
    exact ⟨preprocessing, factors, nonempty, pairwise, observed⟩

/-- The original matrix at zero is singular. -/
private theorem linearMatrixSingular : scalarDeterminant 1 (firstPiece.eval 0) = 0 := by decide +kernel

/-- Locate the original matrix's singular zero reading without a supplied root site or residual. -/
private def linearSingularityLocation :=
  linearDeterminantInventory.locateRationalSingularity linearDeterminantPositive.observed 0 linearMatrixSingular

example :
    let branch := linearDeterminantPositive
    let located := linearSingularityLocation
    Equivalence.NamedEquivalent (CoherentNamed.Coherence.exact ⟨0, 0⟩).name
        (FactorRootCaches.name
          ((linearDeterminantInventory.isolation.positiveRoots branch.preprocessing branch.factors
            branch.nonempty branch.pairwise branch.observed).get located.1.factor) located.1.factorRoot) ×
      PLift (located.1 ∈ Characteristic.RootIndex.enumerate branch.factors) :=
  ⟨linearSingularityLocation.2, ⟨Characteristic.RootIndex.mem_enumerate _⟩⟩

/-- A one-dimensional piece with identically singular original matrices. -/
private def zeroDeterminantPiece : RawPiece 1 :=
  ⟨0, 1, matrixOfFn fun _ _ => ⟨[]⟩⟩

/-- A one-dimensional piece with a nonzero constant original determinant. -/
private def constantDeterminantPiece : RawPiece 1 :=
  ⟨0, 1, matrixOfFn fun _ _ => ⟨[1]⟩⟩

/-- The computed original zero-determinant isolation. -/
private def zeroDeterminantInventory := PieceDeterminantInventory.prepare zeroDeterminantPiece

/-- The computed original constant-determinant isolation. -/
private def constantDeterminantInventory := PieceDeterminantInventory.prepare constantDeterminantPiece

example : (match zeroDeterminantInventory.isolation.result with
  | .zero _ => true
  | _ => false) = true := by decide +kernel

example : (match constantDeterminantInventory.isolation.result with
  | .constant _ _ => true
  | _ => false) = true := by decide +kernel

example (t : Rational) :
    Matrix.Determinant.Laplace.scalarDeterminant 1 (zeroDeterminantPiece.eval t) = 0 :=
  zeroDeterminantInventory.zero_eval (by decide +kernel) t

example (t : Rational) :
    Matrix.Determinant.Laplace.scalarDeterminant 1 (constantDeterminantPiece.eval t) =
      constantDeterminantInventory.polynomial.leadingCoeff ∧
      constantDeterminantInventory.polynomial.leadingCoeff ≠ 0 :=
  constantDeterminantInventory.constant_eval_ne_zero (by decide +kernel) (by decide +kernel) t

/-- The degree of this determinant path is two, although its matrix dimension is one. -/
example : quadraticDeterminantInventory.polynomial.natDegree = 2 := by decide +kernel

/-- The retained determinant polynomial is the original quadratic, including its coefficients. -/
private theorem quadraticDeterminantPolynomial : quadraticDeterminantInventory.polynomial = squarePolynomial := by
  decide +kernel

/-- The irrational track and its certificate transported together along the determinant identity. -/
private def quadraticDeterminantTrackWithRoot :
    (track : Track.Basic.WindingOneTrack quadraticDeterminantInventory.polynomial ambient) ×'
      RootContinuation.CoherentRoot.CertifiedName track :=
  Eq.mp (congrArg (fun polynomial =>
    (track : Track.Basic.WindingOneTrack polynomial ambient) ×'
      RootContinuation.CoherentRoot.CertifiedName track) quadraticDeterminantPolynomial.symm)
    ⟨squareParameterTrack, squareParameter⟩

/-- The same certified source on the original determinant track. -/
private def quadraticDeterminantRoot :
    RootContinuation.CoherentRoot.CertifiedName quadraticDeterminantTrackWithRoot.1 :=
  quadraticDeterminantTrackWithRoot.2

set_option genInjectivity false in
/-- The actual positive branch of the quadratic determinant isolation. -/
private structure QuadraticDeterminantPositive where
  /-- The retained preprocessing from the actual isolation. -/
  preprocessing : Compute.PositivePreprocessing quadraticDeterminantInventory.polynomial
  /-- The actual ordered factors returned by the isolation. -/
  factors : List FTA.Multiplicity.Basic.BoxFactor
  /-- The original returned factor list is nonempty. -/
  nonempty : factors ≠ []
  /-- The original returned factors are pairwise coprime. -/
  pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
    (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor)
  /-- This is the actual original isolation result, not a supplied branch. -/
  observed : quadraticDeterminantInventory.isolation.result = .positive preprocessing factors nonempty pairwise

/-- Compute the actual positive result, excluding zero and constant using the original determinant. -/
private def quadraticDeterminantPositive : QuadraticDeterminantPositive := by
  cases observed : quadraticDeterminantInventory.isolation.result with
  | zero zero =>
    have nonzero : quadraticDeterminantInventory.polynomial.isZero = false := by decide +kernel
    rw [nonzero] at zero
    cases zero
  | constant _ degree =>
    have actual : quadraticDeterminantInventory.polynomial.natDegree = 2 := by decide +kernel
    rw [degree] at actual
    cases actual
  | positive preprocessing factors nonempty pairwise =>
    exact ⟨preprocessing, factors, nonempty, pairwise, observed⟩

/-- Locate the original irrational track through the actual returned positive branch. -/
private def quadraticDeterminantLocated :=
  quadraticDeterminantInventory.locateTrack quadraticDeterminantPositive.observed quadraticDeterminantRoot

set_option genInjectivity false in
/-- The actual nonzero coefficient-computed root-stream result for the determinant. -/
private structure QuadraticDeterminantRootStream where
  /-- The original root-stream result with its dependent site indices. -/
  result : CCL.Polynomial.Basic.NonzeroResult quadraticDeterminantInventory.polynomial
  /-- The result is the original coefficient-computed isolation. -/
  observed : CCL.Polynomial.Build.isolate quadraticDeterminantInventory.polynomial = .nonzero result

/-- Execute the root-stream isolation and exclude the zero determinant branch. -/
private def quadraticDeterminantRootStream : QuadraticDeterminantRootStream := by
  cases observed : CCL.Polynomial.Build.isolate quadraticDeterminantInventory.polynomial with
  | zeroNumerator zero _ =>
    have nonzero : quadraticDeterminantInventory.polynomial.isZero = false := by decide +kernel
    rw [nonzero] at zero
    cases zero
  | nonzero result => exact ⟨result, observed⟩

/-- Construct an admission at an original index of the actual determinant root-stream result. -/
private def quadraticDeterminantAdmission
    (index : CCL.Polynomial.Index.NonzeroResult.RootIndex quadraticDeterminantRootStream.result) :=
  CCL.Polynomial.Admission.ofResult quadraticDeterminantRootStream.result index

/-- Locate every original indexed admission using the actual determinant inventory and its returned caches. -/
example (index : CCL.Polynomial.Index.NonzeroResult.RootIndex quadraticDeterminantRootStream.result) :
    let admission := quadraticDeterminantAdmission index
    let branch := quadraticDeterminantPositive
    let located := quadraticDeterminantInventory.locateAdmission branch.observed admission
    Equivalence.NamedEquivalent
        (CCL.Polynomial.Name.NonzeroResult.rootName quadraticDeterminantRootStream.result index)
        (FactorRootCaches.name
          ((quadraticDeterminantInventory.isolation.positiveRoots branch.preprocessing branch.factors
            branch.nonempty branch.pairwise branch.observed).get located.1.factor) located.1.factorRoot) ×
      PLift (located.1 ∈ Characteristic.RootIndex.enumerate branch.factors) := by
  let admission := quadraticDeterminantAdmission index
  let branch := quadraticDeterminantPositive
  let located := quadraticDeterminantInventory.locateAdmission branch.observed admission
  exact ⟨admission.equivalent.trans located.2,
    ⟨quadraticDeterminantInventory.locateAdmission_mem branch.observed admission⟩⟩

/-- A retained multiplicity site locates in the actual quadratic determinant isolation. -/
example {opposite : RootContinuation.CoherentRoot.GaussianPolynomial}
    {input : Multiplicity.Site.Basic.TrackSiteInput quadraticDeterminantInventory.polynomial opposite}
    (site : Multiplicity.Site.Realization input) :
    let branch := quadraticDeterminantPositive
    let location := quadraticDeterminantInventory.locateSite branch.observed site
    Equivalence.NamedEquivalent site.root.value.name
        (FactorRootCaches.name
          ((quadraticDeterminantInventory.isolation.positiveRoots branch.preprocessing branch.factors
            branch.nonempty branch.pairwise branch.observed).get location.index.factor) location.index.factorRoot) ×
      PLift (location.index ∈ Characteristic.RootIndex.enumerate branch.factors) :=
  ⟨quadraticDeterminantInventory.locateSite_agrees quadraticDeterminantPositive.observed site,
    ⟨(quadraticDeterminantInventory.locateSite quadraticDeterminantPositive.observed site).member⟩⟩

/-- The actual computed location retains its original index, source comparison and enumeration membership. -/
example :
    let branch := quadraticDeterminantPositive
    let location := quadraticDeterminantLocated
    Equivalence.NamedEquivalent quadraticDeterminantRoot.value.name
        (FactorRootCaches.name
          ((quadraticDeterminantInventory.isolation.positiveRoots branch.preprocessing branch.factors
            branch.nonempty branch.pairwise branch.observed).get location.index.factor) location.index.factorRoot) ×
      PLift (location.index ∈ Characteristic.RootIndex.enumerate branch.factors) :=
  ⟨quadraticDeterminantInventory.locateTrack_agrees quadraticDeterminantPositive.observed quadraticDeterminantRoot,
    ⟨quadraticDeterminantLocated.member⟩⟩

/-- The original irrational source supplies its quantitative determinant residual. -/
private theorem quadraticDeterminantResidual (index : Nat) :
    normSq (quadraticDeterminantInventory.polynomial.eval (squareParameter.geometric.sample index)) ≤
      quarterRadius
        (RootContinuation.CoherentRoot.residualScale squarePolynomial ambient squareParameterTrack) index := by
  rw [quadraticDeterminantPolynomial]
  have residual := squareParameter.residual index
  rw [← squareParameter.approximation_eq] at residual
  exact residual

/-- The actual quadratic determinant source is located in its original returned caches. -/
example (preprocessing : Compute.PositivePreprocessing quadraticDeterminantInventory.polynomial)
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : quadraticDeterminantInventory.isolation.result = .positive preprocessing factors nonempty pairwise) :
    let location := quadraticDeterminantInventory.locateSource observed squareParameter.geometric
      (RootContinuation.CoherentRoot.residualScale squarePolynomial ambient squareParameterTrack)
      (RootContinuation.CoherentRoot.residualScale_nonneg squarePolynomial ambient squareParameterTrack)
      quadraticDeterminantResidual
    location.index.factor = location.factor.factorIndex ∧
      location.index ∈ Characteristic.RootIndex.enumerate factors := by
  let location := quadraticDeterminantInventory.locateSource observed squareParameter.geometric
    (RootContinuation.CoherentRoot.residualScale squarePolynomial ambient squareParameterTrack)
    (RootContinuation.CoherentRoot.residualScale_nonneg squarePolynomial ambient squareParameterTrack)
    quadraticDeterminantResidual
  exact ⟨location.factor_eq, location.member⟩

/-- A certified irrational determinant track is located using its own retained residual. -/
example (preprocessing : Compute.PositivePreprocessing quadraticDeterminantInventory.polynomial)
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : quadraticDeterminantInventory.isolation.result = .positive preprocessing factors nonempty pairwise) :
    let location := quadraticDeterminantInventory.locateTrack observed quadraticDeterminantRoot
    Equivalence.NamedEquivalent quadraticDeterminantRoot.value.name
        (FactorRootCaches.name
          ((quadraticDeterminantInventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed).get
            location.index.factor) location.index.factorRoot) ×
      PLift (location.index ∈ Characteristic.RootIndex.enumerate factors) := by
  let location := quadraticDeterminantInventory.locateTrack observed quadraticDeterminantRoot
  exact ⟨quadraticDeterminantInventory.locateTrack_agrees observed quadraticDeterminantRoot, ⟨location.member⟩⟩

/-- The actual positive determinant branch retains its unit, product and weighted original indices. -/
example (preprocessing : Compute.PositivePreprocessing quadraticDeterminantInventory.polynomial)
    (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
    (pairwise : factors.Pairwise fun left right => Gaussian.Multiplicity.CoprimeRelation
      (Part.Factor.toPart left.factor) (Part.Factor.toPart right.factor))
    (observed : quadraticDeterminantInventory.isolation.result = .positive preprocessing factors nonempty pairwise) :
    let unit := Gaussian.Multiplicity.Basis.Positive.unitValue preprocessing.decomposition.multiplicityBasis.entries
    unit ≠ 0 ∧
      quadraticDeterminantInventory.polynomial.normalize = Basic.DensePolynomial.scale unit
        (Gaussian.Multiplicity.Basis.Product.positivePolynomial (factors.map fun factor => factor.entry)) ∧
      scalarDeterminant 1 (quadraticDeterminantPiece.eval 1) =
        unit * Gaussian.Multiplicity.Basis.Positive.positiveValue (factors.map fun factor => factor.entry) ⟨1, 0⟩ ∧
      ((Characteristic.RootIndex.enumerate factors).map Characteristic.RootIndex.multiplicity).foldr Nat.add 0 =
        quadraticDeterminantInventory.polynomial.natDegree :=
  ⟨quadraticDeterminantInventory.positive_unit_ne_zero preprocessing,
    quadraticDeterminantInventory.positive_factorization observed,
    quadraticDeterminantInventory.positive_eval observed 1,
    quadraticDeterminantInventory.positive_enumerate_weighted observed⟩

/-- Read the source and unresolved zero-budget attempt in a returned lookup payload. -/
private def quadraticUnresolvedPosition {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (roots : Characteristic.FactorRoots boxed)
    (root : Characteristic.FactorRoot boxed) (source : FactorRootCaches.Source roots root)
    (inspection : FactorRootCaches.QuadraticInspection roots root 2 0)
    (chain : Chain (piece :: tail)) (position : FactorRootCaches.PositionWith roots root source chain 0 0) : Bool := by
  cases root with
  | linear _ _ _ => exact false
  | higher _ _ _ _ =>
    cases inspection.outcome with
    | ready _ =>
      cases source with
      | none => exact false
      | some _ =>
        exact match position.2 with
          | .unresolved _ _ _ _ _ _ _ =>
            (position.1.interior.map fun scan => scan.attempt.spent) == some 0
          | _ => false
    | polynomialMismatch _ => exact false
    | negativeReal _ => exact false
    | unresolvedGap _ => exact false

/-- Same-track sample readbacks carried by a returned quadratic source. -/
private def quadraticPayloadReadback {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (roots : Characteristic.FactorRoots boxed) (root : Characteristic.FactorRoot boxed)
    (source : FactorRootCaches.Source roots root) : Prop := by
  cases root with
  | linear _ _ _ => exact True
  | higher boxes degree observed index =>
    exact match source with
      | none => True
      | some real => ∀ stage, (real.source.sample stage).im = 0 ∧
          (real.source.sample stage).re =
            ((FactorRootCaches.higherRoot roots boxes degree observed index).approximation.sample stage).re

/-- The returned source itself proves every sample readback. -/
private theorem quadraticPayloadReadback_holds {boxed : FTA.Multiplicity.Basic.BoxFactor}
    (roots : Characteristic.FactorRoots boxed) (root : Characteristic.FactorRoot boxed)
    (source : FactorRootCaches.Source roots root) : quadraticPayloadReadback roots root source := by
  cases root with
  | linear _ _ _ => exact True.intro
  | higher _ _ _ _ =>
    cases source with
    | none => exact True.intro
    | some real => exact fun stage => ⟨real.real stage, real.sameReal stage⟩

/-- A cached lookup retains the readbacks of its own original bounded index. -/
private theorem quadraticLookupReadbacks {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {factors : List FTA.Multiplicity.Basic.BoxFactor} {roots : FactorRootCaches factors}
    {chain : Chain (piece :: tail)} {indices : List (Characteristic.RootIndex factors)}
    (positions : RootPositions roots chain 0 0 indices) (wanted : Characteristic.RootIndex factors) :
    match positions.lookup wanted with
    | none => True
    | some ⟨found, source, _⟩ =>
      let index := indices.get found.val
      quadraticPayloadReadback (roots.get index.factor) index.factorRoot source := by
  cases observed : positions.lookup wanted with
  | none => exact True.intro
  | some retained =>
    rcases retained with ⟨found, source, position⟩
    exact quadraticPayloadReadback_holds _ _ source

/-- Inspect a cached position with its source's same-track sample readbacks. -/
private def quadraticCheckedPosition {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    {boxed : FTA.Multiplicity.Basic.BoxFactor} (roots : Characteristic.FactorRoots boxed)
    (root : Characteristic.FactorRoot boxed) (source : FactorRootCaches.Source roots root)
    (inspection : FactorRootCaches.QuadraticInspection roots root 2 0)
    (_readback : quadraticPayloadReadback roots root source) (chain : Chain (piece :: tail))
    (position : FactorRootCaches.PositionWith roots root source chain 0 0) : Bool :=
  quadraticUnresolvedPosition roots root source inspection chain position

/-- Execute the original determinant isolator, classification, and cached indexed lookup. -/
private def quadraticDeterminantLookup : Bool :=
  match checkChain [quadraticDeterminantPiece] with
  | .error _ => false
  | .ok chain =>
    let inventory := quadraticDeterminantInventory
    match observed : inventory.isolation.result with
    | .positive preprocessing factors nonempty pairwise =>
      let roots := inventory.isolation.positiveRoots preprocessing factors nonempty pairwise observed
      (Characteristic.RootIndex.enumerate factors).any fun wanted =>
        let prepared := QuadraticPosition.prepare roots wanted chain 2 0 0 0
        let positions := prepared.positions
        match observedLookup : positions.lookup wanted with
        | none => false
        | some ⟨found, source, position⟩ =>
          let index := [wanted].get found.val
          have readback := quadraticLookupReadbacks positions wanted
          have same : quadraticPayloadReadback (roots.get index.factor) index.factorRoot source := by
            rw [observedLookup] at readback
            exact readback
          have inspection : FactorRootCaches.QuadraticInspection (roots.get index.factor) index.factorRoot 2 0 := by
            dsimp only [index]
            rw [found.property]
            exact prepared.inspection
          Characteristic.RootIndex.sameIndex index wanted &&
            quadraticCheckedPosition (roots.get index.factor) index.factorRoot source inspection same chain position
    | _ => false

private theorem quadraticDeterminantLookup_success : quadraticDeterminantLookup = true := by decide +kernel

/-- The actual computed quadratic root stream contains an original root index. -/
private theorem quadraticRootIndicesNonempty :
    CCL.Polynomial.Index.NonzeroResult.rootIndices quadraticDeterminantRootStream.result ≠ [] := by
  decide +kernel

/-- Select the first index from the original computed quadratic root stream. -/
private def quadraticOriginalIndex :
    CCL.Polynomial.Index.NonzeroResult.RootIndex quadraticDeterminantRootStream.result :=
  match observed : CCL.Polynomial.Index.NonzeroResult.rootIndices quadraticDeterminantRootStream.result with
  | [] => False.elim (quadraticRootIndicesNonempty observed)
  | index :: _ => index

/-- The same successful lookup validates the original one-piece chain. -/
private def quadraticDeterminantChain : Chain [quadraticDeterminantPiece] := by
  cases observed : checkChain [quadraticDeterminantPiece] with
  | error error =>
    have success := quadraticDeterminantLookup_success
    simp only [quadraticDeterminantLookup, observed] at success
    cases success
  | ok chain => exact chain

/-- Locate the computed admission in the original determinant factor caches. -/
private def quadraticAdmissionLocation :=
  quadraticDeterminantInventory.locateAdmission quadraticDeterminantPositive.observed
    (quadraticDeterminantAdmission quadraticOriginalIndex)

/-- Inspect and classify the located owner with the original fixed zero budget. -/
private def quadraticAdmissionPosition :=
  let branch := quadraticDeterminantPositive
  let roots := quadraticDeterminantInventory.isolation.positiveRoots branch.preprocessing branch.factors
    branch.nonempty branch.pairwise branch.observed
  QuadraticPosition.prepare roots quadraticAdmissionLocation.1 quadraticDeterminantChain 2 0 0 0

/-- Cached lookup finds the classification at the computed original admission's location. -/
example : (quadraticAdmissionPosition.positions.lookup quadraticAdmissionLocation.1).isSome = true := by
  have found := RootPositions.findIndex?_isSome_of_mem.mpr
    (show quadraticAdmissionLocation.1 ∈ [quadraticAdmissionLocation.1] from List.Mem.head _)
  unfold RootPositions.lookup
  split
  next missing => rw [missing] at found; cases found
  next _ _ => rfl

open Purelib.LinearAlgebra.SpectralFlow.Clusters

/-- A narrow cell in the original quadratic determinant piece. -/
private def quadraticPaymentCell : ParameterCell quadraticDeterminantPiece :=
  ⟨45 / 32, 23 / 16, by decide +kernel,
    by change (1 : Rational) ≤ 45 / 32; decide +kernel,
    by change (23 / 16 : Rational) ≤ 2; decide +kernel⟩

/-- The cell's exact coefficient-computed variation, before any boundary scan. -/
example : quadraticPaymentCell.variation = Fraction.Cast.fromInt 529 / Fraction.Cast.fromInt 8192 := by decide +kernel

/-- The candidate cell strictly brackets the positive zero of the quadratic. -/
example : (45 / 32 : Rational) ^ 2 < 2 ∧ 2 < (23 / 16 : Rational) ^ 2 := by
  constructor <;> decide +kernel

/-- The computed variation lies below the proposed common inverse-gap bound. -/
example : 4 * ((1 : Rational) * quadraticPaymentCell.variation) < 3 / 4 := by
  decide +kernel

/-- The original matrix at the cell anchor, shifted by the left boundary. -/
private theorem quadraticLeftAnchor :
    shifted (quadraticDeterminantPiece.eval quadraticPaymentCell.lower) (⟨-2, 0⟩ : Canonical) 0 0 =
      ⟨Fraction.Cast.fromInt 2025 / Fraction.Cast.fromInt 1024, 0⟩ := by
  unfold shifted
  rw [SquareMatrix.add_apply, SquareMatrix.Multiplication.scaleIdentity_apply, ite_eq_left rfl,
    RawPiece.eval, Evaluation.evalMatrix_apply]
  change (matrixOfFn (fun _ _ : Fin 1 => squarePolynomial) _ _).eval _ + _ = _
  rw [matrixOfFn_apply]
  change (Power.Gaussian.rootPolynomial 2 ⟨2, by decide⟩).eval _ + _ = _
  rw [Power.Gaussian.rootPolynomial_eval]
  decide +kernel

/-- The original matrix at the cell anchor, shifted by the right boundary. -/
private theorem quadraticRightAnchor :
    shifted (quadraticDeterminantPiece.eval quadraticPaymentCell.lower) (⟨2, 0⟩ : Canonical) 0 0 =
      ⟨-Fraction.Cast.fromInt 2071 / Fraction.Cast.fromInt 1024, 0⟩ := by
  unfold shifted
  rw [SquareMatrix.add_apply, SquareMatrix.Multiplication.scaleIdentity_apply, ite_eq_left rfl,
    RawPiece.eval, Evaluation.evalMatrix_apply]
  change (matrixOfFn (fun _ _ : Fin 1 => squarePolynomial) _ _).eval _ + _ = _
  rw [matrixOfFn_apply]
  change (Power.Gaussian.rootPolynomial 2 ⟨2, by decide⟩).eval _ + _ = _
  rw [Power.Gaussian.rootPolynomial_eval]
  decide +kernel

/-- Both rational anchor entries have enough magnitude for that gap bound. -/
example : 3 * (Fraction.Cast.fromInt 1024) ^ 2 ≤ (Fraction.Cast.fromInt 2025) ^ 2 ∧
    3 * (Fraction.Cast.fromInt 1024) ^ 2 ≤ (Fraction.Cast.fromInt 2071) ^ 2 := by
  constructor <;> decide +kernel

/-- A one-coordinate solution identifies the original retained inverse entry. -/
private theorem oneInverseEntry (matrix : SquareMatrix Canonical 1)
    (inverse : ScaledInverse matrix) (unit : inverse.scalar = 1)
    (value : Canonical) (solves : matrix 0 0 * value = 1) : inverse.inverse 0 0 = value := by
  let column : Purelib.Data.Vector Canonical 1 := vectorOfFn fun _ => value
  have columnSolves : matrixVector matrix column =
      GaussianColumn.unitColumn 0 := by
    apply vector_ext
    intro row
    refine Purelib.Data.Fin.cases_induction ?_ (fun tail => Fin.elim0 tail) row
    rw [SquareMatrix.Multiplication.matrixVector_apply, Purelib.Algebra.FiniteSum.Fin.sumFin_succ]
    change matrix 0 0 * column 0 + 0 = _
    rw [add_zero, vectorOfFn_apply, solves]
    unfold GaussianColumn.unitColumn
    rw [vectorOfFn_apply]
    split
    · rfl
    · rename_i unequal
      exact False.elim (unequal (by apply Fin.ext; rfl))
  have nonzero : inverse.scalar ≠ 0 := by rw [unit]; decide +kernel
  have result := GaussianColumn.solution_eq_column
    matrix inverse nonzero 0 column columnSolves 0
  rw [unit] at result
  have inverseOne : (1 : Canonical)⁻¹ = 1 := by decide +kernel
  rw [inverseOne, one_mul] at result
  exact result.symm

/-- The norm of a one-dimensional matrix is the quadrance of its retained entry. -/
private theorem oneMatrixNorm (matrix : SquareMatrix Canonical 1) :
    Norm.matrix matrix = normSq (matrix 0 0) := by
  unfold Norm.matrix Norm.vector
  rw [Purelib.Algebra.FiniteSum.Fin.sumFin_succ]
  change _ + 0 = _
  rw [add_zero, Purelib.Algebra.FiniteSum.Fin.sumFin_succ]
  change _ + 0 = _
  rw [add_zero]

/-- A nonzero one-dimensional matrix entry excludes a singular diagonal coordinate. -/
private theorem oneDiagonalNonzero (matrix : SquareMatrix Canonical 1)
    (nonzero : matrix 0 0 ≠ 0) (diagonalization : Diagonalization matrix)
    (index : Fin 1) : diagonalization.diagonal index index ≠ 0 := by
  intro zero
  have action := congrArg (fun values : Purelib.Data.Vector Canonical 1 => values 0)
    (diagonalization.matrix_coordinateVector_zero index zero)
  rw [vectorOfFn_apply, SquareMatrix.Multiplication.matrixVector_apply,
    Purelib.Algebra.FiniteSum.Fin.sumFin_succ] at action
  change matrix 0 0 * diagonalization.coordinateVector index 0 + 0 = 0 at action
  rw [add_zero] at action
  have coordinate : diagonalization.coordinateVector index 0 = 0 := by
    calc
      _ = (matrix 0 0)⁻¹ * (matrix 0 0 * diagonalization.coordinateVector index 0) := by
        rw [← mul_assoc, Purelib.Data.Gaussian.Basic.Canonical.inv_mul_cancel _ nonzero, one_mul]
      _ = 0 := by rw [action, mul_zero]
  apply diagonalization.coordinateVector_ne_zero index
  apply vector_ext
  intro row
  refine Purelib.Data.Fin.cases_induction ?_ (fun tail => Fin.elim0 tail) row
  rw [vectorOfFn_apply]
  exact coordinate

/-- The original left boundary retains its own anchor scan. -/
private def quadraticLeftBoundary :=
  prepareBoundary quadraticDeterminantPiece quadraticDeterminantChain.headHermitian quadraticPaymentCell (-2)

/-- The original right boundary retains its own anchor scan. -/
private def quadraticRightBoundary :=
  prepareBoundary quadraticDeterminantPiece quadraticDeterminantChain.headHermitian quadraticPaymentCell 2

/-- Any clear result of the left anchor scan has the required cached action gap. -/
private theorem quadraticLeftClearGap
    (clear : Diagonalization.EndpointClear quadraticLeftBoundary.anchor.diagonalization) :
    (3 / 4 : Rational) ≤ clear.inverse.actionGap := by
  have entry : clear.inverse.inverse.val.inverse 0 0 =
      ⟨Fraction.Cast.fromInt 1024 / Fraction.Cast.fromInt 2025, 0⟩ := by
    apply oneInverseEntry _ clear.inverse.inverse.val clear.inverse.inverse.property
    rw [quadraticLeftAnchor]
    decide +kernel
  unfold Diagonalization.ClearInverse.actionGap ScaledInverse.actionMajorant
  rw [oneMatrixNorm, entry]
  decide +kernel

/-- Any clear result of the right anchor scan has the required cached action gap. -/
private theorem quadraticRightClearGap
    (clear : Diagonalization.EndpointClear quadraticRightBoundary.anchor.diagonalization) :
    (3 / 4 : Rational) ≤ clear.inverse.actionGap := by
  have entry : clear.inverse.inverse.val.inverse 0 0 =
      ⟨-Fraction.Cast.fromInt 1024 / Fraction.Cast.fromInt 2071, 0⟩ := by
    apply oneInverseEntry _ clear.inverse.inverse.val clear.inverse.inverse.property
    rw [quadraticRightAnchor]
    decide +kernel
  unfold Diagonalization.ClearInverse.actionGap ScaledInverse.actionMajorant
  rw [oneMatrixNorm, entry]
  decide +kernel

/-- The retained left scan must return its own clear inverse. -/
private def quadraticLeftClear :
    {clear : Diagonalization.EndpointClear quadraticLeftBoundary.anchor.diagonalization //
    quadraticLeftBoundary.anchor.outcome = .clear clear} := by
  cases observed : quadraticLeftBoundary.anchor.outcome with
  | singular index zero =>
    have nonzero : shifted (quadraticDeterminantPiece.eval quadraticPaymentCell.lower)
        (⟨-2, 0⟩ : Canonical) 0 0 ≠ 0 := by rw [quadraticLeftAnchor]; decide +kernel
    exact False.elim (oneDiagonalNonzero _ nonzero quadraticLeftBoundary.anchor.diagonalization index zero)
  | clear clear => exact ⟨clear, rfl⟩

/-- The retained right scan must return its own clear inverse. -/
private def quadraticRightClear :
    {clear : Diagonalization.EndpointClear quadraticRightBoundary.anchor.diagonalization //
    quadraticRightBoundary.anchor.outcome = .clear clear} := by
  cases observed : quadraticRightBoundary.anchor.outcome with
  | singular index zero =>
    have nonzero : shifted (quadraticDeterminantPiece.eval quadraticPaymentCell.lower)
        (⟨2, 0⟩ : Canonical) 0 0 ≠ 0 := by rw [quadraticRightAnchor]; decide +kernel
    exact False.elim (oneDiagonalNonzero _ nonzero quadraticRightBoundary.anchor.diagonalization index zero)
  | clear clear => exact ⟨clear, rfl⟩

/-- The computed left variation pays the original clear anchor's action gap. -/
private theorem quadraticLeftPaid :
    4 * ((1 : Rational) * quadraticLeftBoundary.variation) ≤ quadraticLeftClear.val.inverse.actionGap := by
  rw [quadraticLeftBoundary.variation_eq]
  exact (by decide +kernel : 4 * ((1 : Rational) * quadraticPaymentCell.variation) ≤ 3 / 4).trans
    (quadraticLeftClearGap quadraticLeftClear.val)

/-- The computed right variation pays the original clear anchor's action gap. -/
private theorem quadraticRightPaid :
    4 * ((1 : Rational) * quadraticRightBoundary.variation) ≤ quadraticRightClear.val.inverse.actionGap := by
  rw [quadraticRightBoundary.variation_eq]
  exact (by decide +kernel : 4 * ((1 : Rational) * quadraticPaymentCell.variation) ≤ 3 / 4).trans
    (quadraticRightClearGap quadraticRightClear.val)

/-- The actual left boundary preparation returns a paid outcome. -/
private theorem quadraticLeftOutcome :
    match quadraticLeftBoundary.outcome with
    | .clear _ _ _ => True
    | _ => False := by
  cases observed : quadraticLeftBoundary.outcome with
  | singular index zero _ =>
    have nonzero : shifted (quadraticDeterminantPiece.eval quadraticPaymentCell.lower)
        (⟨-2, 0⟩ : Canonical) 0 0 ≠ 0 := by rw [quadraticLeftAnchor]; decide +kernel
    exact False.elim (oneDiagonalNonzero _ nonzero quadraticLeftBoundary.anchor.diagonalization index zero)
  | unresolved clear _ unpaid =>
    apply False.elim
    apply unpaid
    rw [quadraticLeftBoundary.variation_eq]
    exact (by decide +kernel : 4 * ((1 : Rational) * quadraticPaymentCell.variation) ≤ 3 / 4).trans
      (quadraticLeftClearGap clear)
  | clear _ _ _ => exact True.intro

/-- The actual right boundary preparation returns a paid outcome. -/
private theorem quadraticRightOutcome :
    match quadraticRightBoundary.outcome with
    | .clear _ _ _ => True
    | _ => False := by
  cases observed : quadraticRightBoundary.outcome with
  | singular index zero _ =>
    have nonzero : shifted (quadraticDeterminantPiece.eval quadraticPaymentCell.lower)
        (⟨2, 0⟩ : Canonical) 0 0 ≠ 0 := by rw [quadraticRightAnchor]; decide +kernel
    exact False.elim (oneDiagonalNonzero _ nonzero quadraticRightBoundary.anchor.diagonalization index zero)
  | unresolved clear _ unpaid =>
    apply False.elim
    apply unpaid
    rw [quadraticRightBoundary.variation_eq]
    exact (by decide +kernel : 4 * ((1 : Rational) * quadraticPaymentCell.variation) ≤ 3 / 4).trans
      (quadraticRightClearGap clear)
  | clear _ _ _ => exact True.intro

/-- The original candidate cell's full preparation retains both paid boundaries. -/
private def quadraticFullCell :=
  prepareFullCell (epsilon := 1) (by decide) 0 (left := -2) (right := 2) (by decide)
    1 (by decide) (by constructor <;> decide +kernel)
    (hermitian := quadraticDeterminantChain.headHermitian) quadraticPaymentCell none

/-- The actual full-cell attempt enters its paid branch, independently of root location. -/
private theorem quadraticFullCellPaid :
    match quadraticFullCell.outcome with
    | .paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True
    | _ => False := by
  cases observed : quadraticFullCell.outcome with
  | leftUnpaid failure =>
    rw [quadraticFullCell.leftEq] at failure
    rw [show prepareBoundary quadraticDeterminantPiece quadraticDeterminantChain.headHermitian
      quadraticPaymentCell (-2) = quadraticLeftBoundary from rfl] at failure
    have paid := quadraticLeftOutcome
    cases outcome : quadraticLeftBoundary.outcome with
    | singular _ _ _ => rw [outcome] at paid; exact paid.elim
    | unresolved _ _ _ => rw [outcome] at paid; exact paid.elim
    | clear _ _ _ => rw [outcome] at failure; exact failure.elim
  | rightUnpaid failure =>
    have rightEq : quadraticFullCell.rightBoundary = quadraticRightBoundary := by
      unfold quadraticFullCell prepareFullCell prepareCellCount quadraticRightBoundary prepareBoundary
      rfl
    rw [rightEq] at failure
    have paid := quadraticRightOutcome
    cases outcome : quadraticRightBoundary.outcome with
    | singular _ _ _ => rw [outcome] at paid; exact paid.elim
    | unresolved _ _ _ => rw [outcome] at paid; exact paid.elim
    | clear _ _ _ => rw [outcome] at failure; exact failure.elim
  | paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact True.intro

/-- The original second piece as a full-domain single-cell mesh. -/
private def squareRootCellMesh : PieceCellMesh nondiagonalSecond :=
  .single ⟨1, 2, by decide, by decide, by decide⟩

/-- Run the bounded cell locator on the same irrational square-root track. -/
private def squareRootCellAttempt (budget : Nat) :=
  rootCellAttempt (pieces := [nondiagonalFirst, nondiagonalSecond])
    squareParameter ⟨1, by decide⟩ squareRootCellMesh 0 budget

example : (squareRootCellAttempt 0).location (pieces := [nondiagonalFirst, nondiagonalSecond])
  squareParameter ⟨1, by decide⟩ squareRootCellMesh = none := rfl

example : (squareRootCellAttempt 0).spent (pieces := [nondiagonalFirst, nondiagonalSecond])
  squareParameter ⟨1, by decide⟩ squareRootCellMesh = 0 := rfl

/-- The actual initial root box lies in the original second-piece mesh cell. -/
private theorem squareRootInitialCell_found :
    (findBoxCell squareRootCellMesh.cells (squareParameter.stateAt 0).box).isSome = true := by
  rw [squareParameter_initial_box]
  decide +kernel

/-- A positive scan budget returns the original fitting initial cache stage. -/
private theorem squareRootCellAttempt_initial (budget : Nat) :
    let location := (squareRootCellAttempt (budget + 1)).location
      (pieces := [nondiagonalFirst, nondiagonalSecond])
      squareParameter ⟨1, by decide⟩ squareRootCellMesh
    location.isSome = true ∧ location.map (fun located => located.stage) = some 0 := by
  dsimp only
  cases squareRootCellAttempt (budget + 1) with
  | found _ _ _ stageEq _ => exact ⟨rfl, congrArg some stageEq⟩
  | next box boxEq missing _ =>
    have absent := congrArg Option.isSome missing
    have same := congrArg (fun box => (findBoxCell squareRootCellMesh.cells box).isSome) boxEq
    exact Bool.noConfusion (absent.symm.trans (same.trans squareRootInitialCell_found))

/-- The one-stage scan actually returns the original irrational root's cell. -/
private theorem squareRootCellAttempt_found :
    ((squareRootCellAttempt 1).location (pieces := [nondiagonalFirst, nondiagonalSecond])
  squareParameter ⟨1, by decide⟩ squareRootCellMesh).isSome = true :=
  (squareRootCellAttempt_initial 0).1

/-- A later fitting stage guarantees success of the original two-stage cell scan. -/
example : ((squareRootCellAttempt 2).location (pieces := [nondiagonalFirst, nondiagonalSecond])
    squareParameter ⟨1, by decide⟩ squareRootCellMesh).isSome = true := by
  have nested := (RootContinuation.CoherentRoot.state squareParameterTrack 1).refinesAmbient
  rw [← squareParameter.stateAt_eq 1] at nested
  have lower : squareRootCellMesh.head.lower ≤ (squareParameter.stateAt 1).box.xLower := by
    change (1 : Rational) ≤ (squareParameter.stateAt 1).box.xLower
    exact nested.1
  have upper : (squareParameter.stateAt 1).box.xUpper ≤ squareRootCellMesh.head.upper := by
    change (squareParameter.stateAt 1).box.xUpper ≤ (2 : Rational)
    exact (squareParameter_fit_upper 1).le
  exact (squareRootCellAttempt 2).location_isSome_of_fit (pieces := [nondiagonalFirst, nondiagonalSecond])
    squareParameter ⟨1, by decide⟩
    squareRootCellMesh 1 (by decide) (by decide) squareRootCellMesh.head
    (CellMesh.head_mem squareRootCellMesh) lower upper

/-- The same scan actually returns its earlier fitting initial cache stage. -/
example : ((squareRootCellAttempt 2).location (pieces := [nondiagonalFirst, nondiagonalSecond])
    squareParameter ⟨1, by decide⟩ squareRootCellMesh).map (fun located => located.stage) = some 0 :=
  (squareRootCellAttempt_initial 1).2

/-- Original endpoint separations select a cached preparation on the same root mesh. -/
private def squareRootPreparationOfSeparations
    (prepared : MeshPreparation (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel)
      (hermitian := secondOnlyChain.headHermitian) squareRootCellMesh) := by
  have left := squareParameterLeftSeparation.separation
  rw [squareParameterLeftSeparation.current_eq] at left
  have right := squareParameterRightSeparation.separation
  rw [squareParameterRightSeparation.current_eq] at right
  have axis := RootLocation.meetsAxis_of_realSamples squareParameter squareParameterReal (fun _ => rfl)
    (fun _ => rfl) _ (RootContinuation.CoherentRoot.residualScale_nonneg squarePolynomial ambient
      squareParameterTrack) squareParameter_projection_bound squareParameterSeparationStage
  have overlap := RootLocation.overlaps_of_sample (pieces := [nondiagonalFirst, nondiagonalSecond])
    squareParameter ⟨1, by decide⟩
    squareParameterSeparationStage (squareParameter_sample_bounds squareParameterSeparationStage)
  exact (squareRootCellAttempt (squareParameterSeparationStage + 1)).preparationOfSeparations
    (pieces := [nondiagonalFirst, nondiagonalSecond]) squareParameter ⟨1, by decide⟩ squareRootCellMesh
    (epsilon := 1) (by decide) 0 (left := -2) (right := 2) (by decide) 1 (by decide)
    (by constructor <;> decide +kernel) prepared squareRootCellMesh.head
    (CellMesh.head_mem squareRootCellMesh) squareParameterLeftSeparation.index squareParameterRightSeparation.index
    left right (by
      change squareParameterSeparationStage < 0 + (squareParameterSeparationStage + 1)
      rw [Nat.zero_add]
      exact Nat.lt_succ_self _)
    axis overlap

/-- The separation-built preparation keeps the actual original scan result. -/
example (prepared : MeshPreparation (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
    (by decide) 1 (by decide) (by constructor <;> decide +kernel)
    (hermitian := secondOnlyChain.headHermitian) squareRootCellMesh) :
    (squareRootCellAttempt (squareParameterSeparationStage + 1)).location
      (pieces := [nondiagonalFirst, nondiagonalSecond]) squareParameter ⟨1, by decide⟩ squareRootCellMesh =
      some (squareRootPreparationOfSeparations prepared).1.val :=
  (squareRootPreparationOfSeparations prepared).1.property

/-- Two adjacent original cells split the initial irrational root box. -/
private def squareRootSplitMesh : PieceCellMesh nondiagonalSecond :=
  .cons ⟨1, 4 / 3, by decide, by decide, by decide⟩
    (.single ⟨4 / 3, 2, by decide, by decide, by decide⟩)

/-- A box straddling a retained cell boundary is unresolved at that stage. -/
example : findBoxCell squareRootSplitMesh.cells (squareParameter.stateAt 0).box = none := by
  rw [squareParameter_initial_box]
  decide +kernel

/-- The split mesh uses the same original square-root owner and finite request. -/
private def squareRootSplitAttempt (budget : Nat) :=
  rootCellAttempt (pieces := [nondiagonalFirst, nondiagonalSecond])
    squareParameter ⟨1, by decide⟩ squareRootSplitMesh 0 budget

/-- The actual one-stage attempt retains its rejected original box and exhausts its budget. -/
example :
    let attempt := squareRootSplitAttempt 1
    (match attempt with
      | .next box _ _ .exhausted => box = (squareParameter.stateAt 0).box
      | .found _ _ _ _ _ => False) ∧
      attempt.location (pieces := [nondiagonalFirst, nondiagonalSecond])
        squareParameter ⟨1, by decide⟩ squareRootSplitMesh = none ∧
      attempt.spent (pieces := [nondiagonalFirst, nondiagonalSecond])
        squareParameter ⟨1, by decide⟩ squareRootSplitMesh = 1 := by
  dsimp only
  cases result : squareRootSplitAttempt 1 with
  | found box boxEq located stageEq selected =>
    have found := congrArg Option.isSome selected
    simp only [Option.isSome] at found
    rw [boxEq, squareParameter_initial_box] at found
    have impossible : False := by
      revert found
      decide +kernel
    exact impossible.elim
  | next box boxEq unresolved rest =>
    cases rest
    exact ⟨boxEq, rfl, rfl⟩

/-- The successful original irrational-root cell exposes the transported sample bounds. -/
example (stage : Nat) :=
  let located := ((squareRootCellAttempt 1).location (pieces := [nondiagonalFirst, nondiagonalSecond])
    squareParameter ⟨1, by decide⟩ squareRootCellMesh).get squareRootCellAttempt_found
  located.locationCell_bounds squareParameter nondiagonalChain squareParameterReal
    squareParameter_real_agrees (fun _ => rfl) (fun _ => rfl) ⟨1, by decide⟩ squareRootCellMesh stage

/-- The original three pieces each retain their own exact parameter mesh. -/
private def twoJoinMeshes : PieceMeshes [negativeJoinPiece, middleJoinPiece, positiveJoinPiece] :=
  .cons (.single ⟨-2, -1, by decide, by decide, by decide⟩)
    (.cons (.cons ⟨-1, 0, by decide, by decide, by decide⟩
      (.single ⟨0, 1, by decide, by decide, by decide⟩))
      (.cons (.cons ⟨1, 3 / 2, by decide, by decide, by decide⟩
        (.single ⟨3 / 2, 2, by decide, by decide, by decide⟩)) .nil))

/-- A mesh retaining repeated zero-width original cells at an internal boundary. -/
private def repeatedZeroMeshes : PieceMeshes [negativeJoinPiece, middleJoinPiece, positiveJoinPiece] :=
  .cons (.single ⟨-2, -1, by decide, by decide, by decide⟩)
    (.cons (.cons ⟨-1, 0, by decide, by decide, by decide⟩
      (.cons ⟨0, 0, by decide, by decide, by decide⟩
        (.cons ⟨0, 0, by decide, by decide, by decide⟩
          (.single ⟨0, 1, by decide, by decide, by decide⟩))))
      (.cons (.single ⟨1, 2, by decide, by decide, by decide⟩) .nil))

/-- Both copies of the zero-width cell remain distinct original occurrences. -/
example : (repeatedZeroMeshes.incidences 0).map (fun occurrence =>
    (occurrence.1.val, occurrence.2.val)) = [(1, 0), (1, 1), (1, 2), (1, 3)] := by
  decide +kernel

/-- The original join selects one cell from each incident original piece. -/
example : (twoJoinMeshes.incidences 1).map (fun occurrence =>
    (occurrence.1.val, occurrence.2.val)) = [(1, 1), (2, 0)] := by
  decide +kernel

/-- The actual later join retains both original mesh boundary cells and its root coordinate. -/
example : (twoJoinMeshes.joinCells joinTrackRoot twoJoinScanMatch).1.upper =
      (twoJoinMeshes.joinCells joinTrackRoot twoJoinScanMatch).2.lower ∧
    twoJoinScanMatch.candidate.point = ⟨(twoJoinMeshes.joinCells joinTrackRoot twoJoinScanMatch).1.upper, 0⟩ :=
  twoJoinMeshes.joinCells_join joinTrackRoot twoJoinScanMatch

/-- A first-endpoint classification retains the original first mesh cell. -/
private def positiveEndpointMesh : PieceMeshes [positiveJoinPiece] :=
  .cons (.single ⟨1, 2, by decide, by decide, by decide⟩) .nil

example : (positiveEndpointMesh.firstCell).lower = positiveJoinPiece.start :=
  positiveEndpointMesh.firstCell_lower

/-- A last-endpoint classification retains the original last mesh cell. -/
private def middleEndpointMesh : PieceMeshes [middleJoinPiece] :=
  .cons (.cons ⟨-1, 0, by decide, by decide, by decide⟩
    (.single ⟨0, 1, by decide, by decide, by decide⟩)) .nil

example : (middleEndpointMesh.lastCell middleEndpointChain).upper = middleEndpointChain.lastPiece.stop :=
  middleEndpointMesh.lastCell_upper middleEndpointChain

/-- The original positive-root classification selects the first retained endpoint cell. -/
private def classifiedFirstCell :=
  prepareClassifiedRootCells joinTrackRoot positiveRootClassification.1 positiveEndpointMesh 0 0
    (.first positiveEndpointFirstReading.val positiveEndpointFirstReading.property)

example : positiveRootClassification.2 =
    .first positiveEndpointFirstReading.val positiveEndpointFirstReading.property ∧
    classifiedFirstCell.val.lower = positiveJoinPiece.start :=
  ⟨positiveRootClassification_first, positiveEndpointMesh.firstCell_lower⟩

/-- The original positive-root classification selects the last retained endpoint cell. -/
private def classifiedLastCell :=
  prepareClassifiedRootCells joinTrackRoot middleRootClassification.1 middleEndpointMesh 0 0
    (.last middleEndpointLastReading.val middleEndpointLastReading.property)

example : middleRootClassification.2 = .last middleEndpointLastReading.val middleEndpointLastReading.property ∧
    classifiedLastCell.val.upper = middleEndpointChain.lastPiece.stop :=
  ⟨middleRootClassification_last, middleEndpointMesh.lastCell_upper middleEndpointChain⟩

/-- Classify the original root against the same three-piece chain and cached join scan. -/
private def twoJoinClassification :=
  RootLocation.classify joinTrackRoot joinTrackInput.toPositive twoJoinChain none 0 0

private theorem twoJoinClassification_join_read :
    twoJoinClassification.1.joins.find? = some twoJoinScanMatch := by
  change twoJoinScan.find? = some twoJoinScanMatch
  exact (Option.some_get twoJoinScan_found).symm

/-- The original cached later-join match selects both original mesh cells. -/
private def classifiedJoinCells :=
  prepareClassifiedRootCells joinTrackRoot twoJoinClassification.1 twoJoinMeshes 0 0
    (.join twoJoinScanMatch twoJoinClassification_join_read)

example : classifiedJoinCells.val.1.upper = classifiedJoinCells.val.2.lower ∧
    twoJoinScanMatch.candidate.point = ⟨classifiedJoinCells.val.1.upper, 0⟩ :=
  classifiedJoinCells.property

/-- Reuse the existing finite-budget path preparation at the matched original join. -/
private def twoJoinPrepared :=
  preparePathMeshes (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
    (by decide) 1 (by decide) (by constructor <;> decide +kernel) twoJoinChain twoJoinMeshes

/-- Select both cached cell preparations using the original tracked join incidence. -/
private def classifiedJoinPreparation :=
  twoJoinPrepared.atRootJoin (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
    (by decide) 1 (by decide) (by constructor <;> decide +kernel) twoJoinScanMatch.location

example : classifiedJoinPreparation.val.first =
      [negativeJoinPiece, middleJoinPiece, positiveJoinPiece].get twoJoinScanMatch.location.leftIndex ∧
    classifiedJoinPreparation.val.next =
      [negativeJoinPiece, middleJoinPiece, positiveJoinPiece].get twoJoinScanMatch.location.rightIndex :=
  classifiedJoinPreparation.property

/-- The cached classifier selects the same original later join. -/
private theorem twoJoinClassification_join :
    twoJoinClassification.2 = .join twoJoinScanMatch twoJoinClassification_join_read := by
  have notAbove : ¬ 0 < twoJoinClassification.1.domain.current.box.yLower := by
    rw [RootLocation.DomainCheck.current_eq, joinTrack_initial_box]
    decide +kernel
  have notBelow : ¬ twoJoinClassification.1.domain.current.box.yUpper < 0 := by
    rw [RootLocation.DomainCheck.current_eq, joinTrack_initial_box]
    decide +kernel
  have firstNone : twoJoinClassification.1.endpoints.first.scalar? = none := by
    change (PointComparison.prepare joinTrackRoot joinTrackInput.toPositive
      ⟨negativeJoinPiece.start, 0⟩ 0).scalar? = none
    unfold PointComparison.prepare
    rw [dite_eq_right (by decide +kernel)]
    rfl
  have lastNone : twoJoinClassification.1.endpoints.last.scalar? = none := by
    change (PointComparison.prepare joinTrackRoot joinTrackInput.toPositive
      ⟨twoJoinChain.lastPiece.stop, 0⟩ 0).scalar? = none
    unfold PointComparison.prepare
    rw [dite_eq_right (by decide +kernel)]
    rfl
  change twoJoinClassification.1.classify = _
  unfold RootLocation.ClassificationCache.classify
  simp only [dite_eq_right notAbove, dite_eq_right notBelow]
  split
  next reading selected =>
    have actual := twoJoinClassification.1.endpoints.firstScalar?_eq.symm.trans selected
    rw [actual] at firstNone
    cases firstNone
  next selected =>
    split
    next reading selectedLast =>
      have actual := twoJoinClassification.1.endpoints.lastScalar?_eq.symm.trans selectedLast
      rw [actual] at lastNone
      cases lastNone
    next selectedLast =>
      split
      next found selectedJoin =>
        have equal : found = twoJoinScanMatch :=
          Option.some.inj (selectedJoin.symm.trans twoJoinClassification_join_read)
        cases equal
        rfl
      next selectedJoin =>
        have selected := twoJoinClassification_join_read
        rw [selectedJoin] at selected
        cases selected

example : twoJoinClassification.2 = .join twoJoinScanMatch twoJoinClassification_join_read ∧
    classifiedJoinCells.val.1.upper = classifiedJoinCells.val.2.lower :=
  ⟨twoJoinClassification_join, classifiedJoinCells.property.1⟩

/-- The computed classification selects cells and preparations from the same retained path attempt. -/
private def classifiedPreparedJoin :=
  twoJoinPrepared.classifyPreparedRootCells joinTrackRoot (epsilon := 1) (by decide) 0
    (left := -2) (right := 2) (by decide) 1 (by decide) (by constructor <;> decide +kernel)
    twoJoinClassification.1 0 0

example : classifiedPreparedJoin.1 = .join twoJoinScanMatch twoJoinClassification_join_read :=
  (twoJoinPrepared.classifyPreparedRootCells_classification joinTrackRoot (epsilon := 1) (by decide) 0
    (left := -2) (right := 2) (by decide) 1 (by decide) (by constructor <;> decide +kernel)
    twoJoinClassification.1 0 0).trans twoJoinClassification_join

/-- The selected join preparations use both cells from the retained path attempt's meshes. -/
example :=
  twoJoinPrepared.atRootJoin_cells joinTrackRoot (epsilon := 1) (by decide) 0
    (left := -2) (right := 2) (by decide) 1 (by decide) (by constructor <;> decide +kernel) twoJoinScanMatch

/-- The first-endpoint classifier reads the preparation on its own selected mesh. -/
private def classifiedPreparedFirst :=
  (preparePathMeshes (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
    (by decide) 1 (by decide) (by constructor <;> decide +kernel) positiveEndpointChain positiveEndpointMesh)
      |>.classifyPreparedRootCells joinTrackRoot (epsilon := 1) (by decide) 0
        (left := -2) (right := 2) (by decide) 1 (by decide) (by constructor <;> decide +kernel)
        positiveRootClassification.1 0 0

example : classifiedPreparedFirst.1 = .first positiveEndpointFirstReading.val positiveEndpointFirstReading.property :=
  (PathMeshAttempts.classifyPreparedRootCells_classification joinTrackRoot (epsilon := 1) (by decide) 0
    (left := -2) (right := 2) (by decide) 1 (by decide) (by constructor <;> decide +kernel)
    positiveRootClassification.1 _ 0 0).trans positiveRootClassification_first

/-- The last-endpoint classifier reads the preparation on its own selected mesh. -/
private def classifiedPreparedLast :=
  (preparePathMeshes (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
    (by decide) 1 (by decide) (by constructor <;> decide +kernel) middleEndpointChain middleEndpointMesh)
      |>.classifyPreparedRootCells joinTrackRoot (epsilon := 1) (by decide) 0
        (left := -2) (right := 2) (by decide) 1 (by decide) (by constructor <;> decide +kernel)
        middleRootClassification.1 0 0

example : classifiedPreparedLast.1 = .last middleEndpointLastReading.val middleEndpointLastReading.property :=
  (PathMeshAttempts.classifyPreparedRootCells_classification joinTrackRoot (epsilon := 1) (by decide) 0
    (left := -2) (right := 2) (by decide) 1 (by decide) (by constructor <;> decide +kernel)
    middleRootClassification.1 _ 0 0).trans middleRootClassification_last

end TestPurelib.LinearAlgebra.Matrix.HermitianInertia
