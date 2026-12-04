module

public import Purelib.Curves.Hyperelliptic.Preparation.Nodal.Global
public import Purelib.Curves.Hyperelliptic.Preparation.Nodal.Parameter
public import Purelib.Polynomial.Approximation.CoherentEvaluation.Bivariate
import Purelib.Polynomial.Dense.Gaussian.Coprime.Decision
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! # A global node when a retained algebraic parameter has a scalar fibre

Constant remainders on the original annihilator give an exact coefficient
table for the entire fibre. The original table supplies the global gcd and
cofactor, and the original parameter supplies the local derivative decisions
at the actual point selected by that gcd.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Preparation.Nodal.Parameter

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticDegreeShape)
open Purelib.Polynomial
open Approximation.CoherentEvaluation (FibreReduction)
open Dense
open Dense.Bivariate.Basic (GaussianBivariate)
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

set_option genInjectivity false in
/-- Global coefficient conditions and original local derivative decisions on the retained scalar fibre. -/
inductive FibreOutcome {parameter : CoherentNamed} (source : Sidecar parameter) {family : GaussianBivariate}
    (genus : Nat) (fibre : FibreReduction.Specialization source.polynomial family) where
  /-- The specialized spatial polynomial vanishes identically. -/
  | zero (proof : fibre.polynomial.val.isZero = true)
  /-- The specialized spatial degree has neither requested genus shape. -/
  | wrongDegree (odd : fibre.polynomial.val.natDegree ≠ 2 * genus + 1)
      (even : fibre.polynomial.val.natDegree ≠ 2 * genus + 2)
  /-- The actual derivative gcd is constant and the specialized polynomial is squarefree. -/
  | squarefree (shape : HyperellipticDegreeShape fibre.polynomial.val genus)
      (certificate : Squarefree.Basic.SquarefreeCertificate fibre.polynomial.val)
  /-- The actual derivative gcd has degree at least two. -/
  | nonlinearCommon (shape : HyperellipticDegreeShape fibre.polynomial.val genus)
      (common : {value : Dense.GCD.BezoutResult fibre.polynomial.val (GCD.derivative fibre.polynomial.val) //
        value = Gaussian.GCD.extendedGCD fibre.polynomial.val (GCD.derivative fibre.polynomial.val)})
      (degree : 2 ≤ common.val.gcd.natDegree)
  /-- The unique global node and the original local conditions at its same coefficient-selected point. -/
  | node (global : GlobalNode fibre.polynomial.val genus)
      (localInspection : Inspection family global.linear.val.point source)

constructive_injectivity FibreOutcome

/-- Check the exact fibre gcd and inspect the original parameter at the actual linear gcd's spatial point. -/
private def inspectFibreShape {parameter : CoherentNamed} (source : Sidecar parameter) {family : GaussianBivariate}
    (genus : Nat) (fibre : FibreReduction.Specialization source.polynomial family)
    (nonzero : fibre.polynomial.val.isZero = false)
    (shape : HyperellipticDegreeShape fibre.polynomial.val genus) :
    FibreOutcome source genus fibre :=
  let polynomial := fibre.polynomial.val
  let common := Gaussian.GCD.extendedGCD polynomial (GCD.derivative polynomial)
  if constant : common.gcd.natDegree = 0 then
    .squarefree shape (Coprime.Decision.certificateOfConstantGCD polynomial (GCD.derivative polynomial)
      common rfl (common.nonzero (.inl nonzero)) constant)
  else if linear : common.gcd.natDegree = 1 then
    let global := GlobalNode.ofLinearGCD nonzero shape ⟨common, rfl⟩ linear
    .node global (inspect family global.linear.val.point source)
  else .nonlinearCommon shape ⟨common, rfl⟩ (by change 2 ≤ common.gcd.natDegree; omega0)

/-- Check the complete exact scalar fibre for the requested genus shape and a unique ordinary node. -/
private def inspectScalarFibre {parameter : CoherentNamed} (source : Sidecar parameter) {family : GaussianBivariate}
    (genus : Nat) (fibre : FibreReduction.Specialization source.polynomial family) :
    FibreOutcome source genus fibre := by
  let polynomial := fibre.polynomial.val
  match zero : polynomial.isZero with
  | true => exact .zero zero
  | false =>
    if odd : polynomial.natDegree = 2 * genus + 1 then
      exact inspectFibreShape source genus fibre zero (.odd odd)
    else if even : polynomial.natDegree = 2 * genus + 2 then
      exact inspectFibreShape source genus fibre zero (.even even)
    else exact .wrongDegree odd even

set_option genInjectivity false in
/-- Report the original scalar test, with a global inspection when that test is complete. -/
inductive FibreResult {parameter : CoherentNamed} (source : Sidecar parameter)
    (family : GaussianBivariate) (genus : Nat)
    {reduction : FibreReduction source.polynomial family.coeffs}
    (test : FibreReduction.Outcome source.polynomial reduction) where
  /-- The scalar remainder test could not realize the whole original fibre. -/
  | unresolved (computed : test.scalarTable? = none)
  /-- Inspect the same exact specialized coefficient table selected by the finite scalar test. -/
  | scalar (table : FibreReduction.Scalar source.polynomial reduction)
      (computed : test.scalarTable? = some table)
      (polynomial : {value : CoefficientPolynomial // value = ⟨table.coeffs⟩})
      (outcome : FibreOutcome source genus ⟨reduction, table, polynomial⟩)

constructive_injectivity FibreResult

set_option genInjectivity false in
/-- Retain the original parameter divisions, their scalar test and the resulting finite fibre inspection. -/
structure FibreInspection (family : GaussianBivariate) (genus : Nat)
    {parameter : CoherentNamed} (source : Sidecar parameter) where
  /-- The original ordered coefficient reductions on the original parameter annihilator. -/
  reduction : FibreReduction source.polynomial family.coeffs
  /-- The finite scalar test records the first unresolved coefficient if one occurs. -/
  scalarTest : FibreReduction.Outcome source.polynomial reduction
  /-- On complete scalar readback, use that exact table for the original global certificate. -/
  result : FibreResult source family genus scalarTest

constructive_injectivity FibreInspection

/-- Compute the original global fibre and local parameter conditions whenever every remainder is constant. -/
def inspectFibre (family : GaussianBivariate) (genus : Nat)
    {parameter : CoherentNamed} (source : Sidecar parameter) : FibreInspection family genus source :=
  let reduction := FibreReduction.build source.polynomial family.coeffs
  let test := reduction.inspect
  let result : FibreResult source family genus test :=
    match computed : test.scalarTable? with
    | none => .unresolved computed
    | some scalar =>
      let polynomial : {value : CoefficientPolynomial // value = ⟨scalar.coeffs⟩} := ⟨⟨scalar.coeffs⟩, rfl⟩
      .scalar scalar computed polynomial (inspectScalarFibre source genus ⟨reduction, scalar, polynomial⟩)
  ⟨reduction, test, result⟩

end Purelib.Curves.Hyperelliptic.Preparation.Nodal.Parameter

end
