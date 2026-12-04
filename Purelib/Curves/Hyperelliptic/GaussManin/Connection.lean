module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Algebra.Quadratic.Pair.Polynomial
public import Purelib.Data.Rat.AccuracyRequest
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients
public import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.Connection
public import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.Connection.Exact
public import Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic
public import Purelib.Curves.Hyperelliptic.Differentials.OddPower.Derivative.Parameter
public import Purelib.Curves.Hyperelliptic.Differentials.OddPower.Reduction
public import Purelib.Curves.Hyperelliptic.Family
public import Purelib.Curves.Hyperelliptic.GaussManin.Transport
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodBank
public import Purelib.Data.Vector.Dependent
public import Purelib.Polynomial.Dense.Bivariate.Resultant
public import Purelib.Riemann.Paths.OwnerTraceReadings
public import Purelib.Riemann.Periods.PeriodTheorem
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Basic

open Purelib.Data.Rat (AccuracyRequest)
/-! # Hypothesis-free arbitrary-genus hyperelliptic Gauss–Manin connection

Implements the headline theorem `gaussManinConnectionTheorem` uniformly across
arbitrary genus and both degree parities (`2g + 1` and `2g + 2`), taking only an
intrinsic `RegularHyperellipticFamily` with no caller-supplied connection
matrices, primitive-boundary certificates, sample-comparison inequalities, or
period jets.

At every regular parameter in `family.region`, constructs internally the exact
regular fibre, infinity jet, squarefree reduction preparation, complete
`2g × 2g` algebraic Gauss–Manin connection bank (`ConnectionBank`), exact
primitives with formal derivative certificates, rational-expression equality
modulo exact derivatives, uniqueness of every row's coordinates, returning-path
primitive boundary cancellation observations, and lifted-grid period banks.
-/

public section

namespace Purelib.Curves.Hyperelliptic.GaussManin.Connection

open Purelib.Algebra.Quadratic.Pair.Polynomial (Expression)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients (Jet)
open Purelib.Curves.Hyperelliptic.Differentials.Basis
open Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Derivative.Parameter (Fibre)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Reduction (Preparation)
open Purelib.Curves.Hyperelliptic.Family
open Purelib.Curves.Hyperelliptic.GaussManin.Transport
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodBank
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Bivariate.Resultant (derivativeResultant)
open Purelib.Riemann.Paths
open Purelib.Riemann.Paths.OwnerTraceReadings (Owner OwnerJoin)
open Purelib.Riemann.Periods.PeriodTheorem

set_option genInjectivity false in
/-- Complete Stage-4 Gauss–Manin connection package at a single regular parameter of a family.

Retains the specialized regular fibre, infinity jet, squarefree reduction
preparation, complete `2g × 2g` connection bank (odd `2g + 1` or corrected-even
`2g + 2`), exact primitives, modulo-exact algebraic identities, coordinate
uniqueness, and the fibre's lifted-grid period bank and `PeriodTheorem.Result`.
-/
structure FibreConnection (family : RegularHyperellipticFamily) (parameter : Canonical)
    (leading : (family.coefficients.coeffs.headD 0).eval parameter ≠ 0)
    (resultant : (derivativeResultant family.coefficients
      (family.coefficients.coeffs.length - 1)).eval parameter ≠ 0) where
  /-- Exact specialized regular hyperelliptic fibre at `parameter`. -/
  fibre : Fibre (genus := family.genus) family.coefficients parameter
  /-- Canonical infinity jet on the specialized fibre. -/
  jet : Jet fibre.val
  /-- Squarefree reduction preparation on the specialized fibre. -/
  preparation : Preparation fibre.val.polynomial fibre.val.squarefree
  /-- Complete `2g`-row algebraic Gauss–Manin connection bank (both parities). -/
  bank : ConnectionBank family.coefficients parameter fibre jet preparation (fun _ => leading)
  /-- Actual lifted punctured-grid period bank on the same fibre. -/
  periodBank : PairedPeriodBank fibre.val
  /-- Unconditional `riemann_period_theorem` certificate on the same fibre. -/
  periods : Result fibre.val

constructive_injectivity FibreConnection

namespace FibreConnection

variable {family : RegularHyperellipticFamily} {parameter : Canonical}
    {leading : (family.coefficients.coeffs.headD 0).eval parameter ≠ 0}
    {resultant : (derivativeResultant family.coefficients
      (family.coefficients.coeffs.length - 1)).eval parameter ≠ 0}

/-- Read the `(row, col)` entry of the `2g × 2g` algebraic Gauss–Manin connection matrix. -/
@[expose] def matrix (conn : FibreConnection family parameter leading resultant)
    (row col : Fin (2 * family.genus)) : Canonical :=
  conn.bank.coefficient row col

/-- Read the full `2g`-entry coordinate vector for connection row `index`. -/
@[expose] def rowCoordinates (conn : FibreConnection family parameter leading resultant)
    (index : Fin (2 * family.genus)) : Purelib.Data.Vector Canonical (2 * family.genus) :=
  conn.bank.coordinates index

/-- Read both exact algebraic primitives retained for connection row `index`. -/
@[expose] def primitives (conn : FibreConnection family parameter leading resultant)
    (index : Fin (2 * family.genus)) :
    OddPowerDifferential conn.fibre.val.polynomial × OddPowerDifferential conn.fibre.val.polynomial :=
  conn.bank.primitives index

/-- Read the combined exact rational primitive expression for connection row `index`. -/
@[expose] def rowPrimitive (conn : FibreConnection family parameter leading resultant)
    (index : Fin (2 * family.genus)) : Expression conn.fibre.val.polynomial :=
  conn.bank.rowPrimitive index

/-- Both retained primitives for every connection row satisfy exact formal derivative identities. -/
theorem primitives_exact (conn : FibreConnection family parameter leading resultant)
    (index : Fin (2 * family.genus)) :
    let original := conn.primitives index
    let retained := (conn.bank.row index).1
    original.1.denominatorPairs = 0 ∧ original.2.denominatorPairs = 0 ∧
      original.1.coefficient.derivative.Equal retained.1.1.specification.differential.coefficient ∧
      original.2.coefficient.derivative.Equal retained.2.1.val.specification.differential.coefficient :=
  conn.bank.primitives_exact index

/-- Every connection row equals its stored basis combination modulo the exact primitive derivative. -/
theorem row_mod_exact (conn : FibreConnection family parameter leading resultant)
    (index : Fin (2 * family.genus)) :
    (columnDifferential family.coefficients parameter conn.fibre conn.jet index).coefficient.Equal
      ((differential conn.fibre.val conn.jet (conn.rowCoordinates index)).coefficient.add
        (conn.rowPrimitive index).derivative) :=
  conn.bank.row_mod_exact index

/-- Every connection row is the unique basis-coordinate representative modulo admitted rational derivatives. -/
theorem row_coordinates_unique (conn : FibreConnection family parameter leading resultant)
    (index : Fin (2 * family.genus)) (alternative : Purelib.Data.Vector Canonical (2 * family.genus))
    (primitive : Expression conn.fibre.val.polynomial) (admitted : primitive.denominator.isZero = false)
    (identity : (columnDifferential family.coefficients parameter conn.fibre conn.jet index).coefficient.Equal
      ((differential conn.fibre.val conn.jet alternative).coefficient.add primitive.derivative)) :
    conn.rowCoordinates index = alternative :=
  conn.bank.row_coordinates_unique index alternative primitive admitted identity

/-- Pointwise denominator-cleared algebraic connection identity for every row at any point. -/
theorem row_coefficient_eq (conn : FibreConnection family parameter leading resultant)
    (index : Fin (2 * family.genus)) (point : Canonical) :
    let input := columnDifferential family.coefficients parameter conn.fibre conn.jet index
    let retained := (conn.bank.row index).1
    let value := conn.fibre.val.polynomial.eval point
    (input.scale * input.numerator.eval point) * value =
      (combination conn.fibre.val conn.jet (conn.rowCoordinates index)).eval point *
          value ^ (input.denominatorPairs + 1) +
        (retained.2.1.val.specification.differential.scale *
          retained.2.1.val.specification.differential.numerator.eval point) *
          value ^ input.denominatorPairs +
        retained.1.exactCoefficient point * value :=
  conn.bank.row_coefficient_eq index point

/-- Observe exact primitive boundary cancellation for all `2g` connection rows on any returning owner path. -/
def observePrimitives (conn : FibreConnection family parameter leading resultant)
    {base : Canonical} {start finish : Owner (conn.fibre.val.polynomial.eval base)}
    (path : OwnerTracePath.OwnerPath conn.fibre.val.polynomial base start base finish)
    (join : OwnerJoin finish start) (request : Fin (2 * family.genus) → AccuracyRequest) :
    DependentVector (fun index : Fin (2 * family.genus) =>
      Reduced.PrimitiveObservations (conn.bank.row index).1 path join (request index)) :=
  conn.bank.observePrimitives path join request

end FibreConnection

set_option genInjectivity false in
/-- Complete Stage-4 Gauss–Manin connection result for any regular hyperelliptic family.

Uniformly produces, at every regular parameter in `family.region`, the complete
`2g × 2g` algebraic Gauss–Manin connection bank, exact primitives, coordinate
uniqueness, primitive boundary cancellation observations, and lifted-grid period
banks across both odd (`2g + 1`) and even (`2g + 2`) degree parities.
-/
structure ConnectionResult (family : RegularHyperellipticFamily) where
  /-- Construct the full `FibreConnection` package at any regular parameter in `family.region`. -/
  atPoint : (parameter : Canonical) → (inside : family.region parameter) →
    FibreConnection family parameter (family.leading_nonzero inside) (family.resultant_nonzero inside)
  /-- The specialized curve at every regular parameter matches the family specialization literally. -/
  fibre_eq : ∀ (parameter : Canonical) (inside : family.region parameter),
    (atPoint parameter inside).fibre.val.polynomial =
      Purelib.Polynomial.Dense.Bivariate.Specialization.atInner parameter family.coefficients

constructive_injectivity ConnectionResult

/-- Build a `FibreConnection` internally at any regular parameter with nonvanishing leading coefficient
and derivative resultant via `ConnectionBank.ofRegularSpecialization`. -/
def buildFibreConnection (family : RegularHyperellipticFamily) (parameter : Canonical)
    (leading : (family.coefficients.coeffs.headD 0).eval parameter ≠ 0)
    (resultant : (derivativeResultant family.coefficients
      (family.coefficients.coeffs.length - 1)).eval parameter ≠ 0) :
    FibreConnection family parameter leading resultant :=
  let built := ConnectionBank.ofRegularSpecialization family.coefficients family.degreeShape parameter
    leading resultant
  { fibre := built.1
    jet := built.2.1
    preparation := built.2.2.1
    bank := built.2.2.2
    periodBank := PairedPeriodBank.ofCurve built.1.val
    periods := riemann_period_theorem built.1.val }

/-- Construct the Stage-4 `FibreConnection` at the start endpoint of any `AdmissibleParameterPath`,
requiring no separate `family.region` membership hypothesis. -/
def FibreConnection.ofPathStart (family : RegularHyperellipticFamily) {start finish : Canonical}
    (path : AdmissibleParameterPath family start finish) :
    FibreConnection family start path.startLeading_nonzero path.startResultant_nonzero :=
  buildFibreConnection family start path.startLeading_nonzero path.startResultant_nonzero

/-- Construct the Stage-4 `FibreConnection` at the finish endpoint of any `AdmissibleParameterPath`,
requiring no separate `family.region` membership hypothesis. -/
def FibreConnection.ofPathFinish (family : RegularHyperellipticFamily) {start finish : Canonical}
    (path : AdmissibleParameterPath family start finish) :
    FibreConnection family finish path.finishLeading_nonzero path.finishResultant_nonzero :=
  buildFibreConnection family finish path.finishLeading_nonzero path.finishResultant_nonzero

/-- Headline Theorem 3: Hypothesis-free arbitrary-genus Gauss–Manin connection theorem.

Takes only an intrinsic `RegularHyperellipticFamily` (in either odd `2g + 1` or
even `2g + 2` degree parity) and constructs internally at every regular parameter
its specialized curve, infinity jet, squarefree reduction preparation, complete
`2g × 2g` algebraic Gauss–Manin connection bank, exact primitives, modulo-exact
reductions, coordinate uniqueness, returning-path primitive boundary
cancellation observations, and lifted-grid period bank.
-/
def gaussManinConnectionTheorem (family : RegularHyperellipticFamily) :
    ConnectionResult family where
  atPoint := fun parameter inside =>
    buildFibreConnection family parameter (family.leading_nonzero inside) (family.resultant_nonzero inside)
  fibre_eq := fun parameter inside =>
    (buildFibreConnection family parameter (family.leading_nonzero inside)
      (family.resultant_nonzero inside)).fibre.property

/-- At a stationary admissible path, `gaussManinConnectionTheorem` and `gaussManinTransportTheorem`
realize the exact same specialized polynomial fibre. -/
theorem connection_transport_same_fibre (family : RegularHyperellipticFamily)
    (parameter : Canonical) (inside : family.region parameter) :
    ((gaussManinConnectionTheorem family).atPoint parameter inside).fibre.val.polynomial =
      (gaussManinTransportTheorem family (.nil parameter inside)).sourceCurve.val.polynomial :=
  ((gaussManinConnectionTheorem family).fibre_eq parameter inside).trans
    (gaussManinTransportTheorem family (.nil parameter inside)).sourceCurve.property.symm

end Purelib.Curves.Hyperelliptic.GaussManin.Connection

end
