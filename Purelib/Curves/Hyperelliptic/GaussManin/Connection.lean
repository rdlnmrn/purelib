module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.Connection.Observation
public import Purelib.Curves.Hyperelliptic.GaussManin.Algebraic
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
public import Purelib.Curves.Hyperelliptic.PicardLefschetz
public import Purelib.Data.Gaussian.Basic
public import Purelib.Topology.Knot.Braid.Word.Basic
public import Purelib.Topology.Surface.CellularHomology
public import Purelib.Topology.Surface.CellularHomology.Transvection
import Purelib.Data.Vector.Basic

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
open Purelib.Curves.Hyperelliptic.GaussManin.Algebraic
open Purelib.Curves.Hyperelliptic.GaussManin.Transport
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.PeriodBank
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat (AccuracyRequest)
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
      (family.coefficients.coeffs.length - 1)).eval parameter ≠ 0)
    extends AlgebraicFibreConnection family parameter leading resultant where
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
  conn.toAlgebraicFibreConnection.matrix row col

/-- Read the full `2g`-entry coordinate vector for connection row `index`. -/
@[expose] def rowCoordinates (conn : FibreConnection family parameter leading resultant)
    (index : Fin (2 * family.genus)) : Purelib.Data.Vector Canonical (2 * family.genus) :=
  conn.toAlgebraicFibreConnection.rowCoordinates index

/-- Read both exact algebraic primitives retained for connection row `index`. -/
@[expose] def primitives (conn : FibreConnection family parameter leading resultant)
    (index : Fin (2 * family.genus)) :
    OddPowerDifferential conn.fibre.val.polynomial × OddPowerDifferential conn.fibre.val.polynomial :=
  conn.toAlgebraicFibreConnection.primitives index

/-- Read the combined exact rational primitive expression for connection row `index`. -/
@[expose] def rowPrimitive (conn : FibreConnection family parameter leading resultant)
    (index : Fin (2 * family.genus)) : Expression conn.fibre.val.polynomial :=
  conn.toAlgebraicFibreConnection.rowPrimitive index

/-- Both retained primitives for every connection row satisfy exact formal derivative identities. -/
theorem primitives_exact (conn : FibreConnection family parameter leading resultant)
    (index : Fin (2 * family.genus)) :
    let original := conn.primitives index
    let retained := (conn.bank.row index).1
    original.1.denominatorPairs = 0 ∧ original.2.denominatorPairs = 0 ∧
      original.1.coefficient.derivative.Equal retained.chain.1.specification.differential.coefficient ∧
      original.2.coefficient.derivative.Equal retained.degree.specification.differential.coefficient :=
  conn.toAlgebraicFibreConnection.primitives_exact index

/-- Every connection row equals its stored basis combination modulo the exact primitive derivative. -/
theorem row_mod_exact (conn : FibreConnection family parameter leading resultant)
    (index : Fin (2 * family.genus)) :
    (columnDifferential family.coefficients parameter conn.fibre conn.jet index).coefficient.Equal
      ((differential conn.fibre.val conn.jet (conn.rowCoordinates index)).coefficient.add
        (conn.rowPrimitive index).derivative) :=
  conn.toAlgebraicFibreConnection.row_mod_exact index

/-- Every connection row is the unique basis-coordinate representative modulo admitted rational derivatives. -/
theorem row_coordinates_unique (conn : FibreConnection family parameter leading resultant)
    (index : Fin (2 * family.genus)) (alternative : Purelib.Data.Vector Canonical (2 * family.genus))
    (primitive : Expression conn.fibre.val.polynomial) (admitted : primitive.denominator.isZero = false)
    (identity : (columnDifferential family.coefficients parameter conn.fibre conn.jet index).coefficient.Equal
      ((differential conn.fibre.val conn.jet alternative).coefficient.add primitive.derivative)) :
    conn.rowCoordinates index = alternative :=
  conn.toAlgebraicFibreConnection.row_coordinates_unique index alternative primitive admitted identity

/-- Pointwise denominator-cleared algebraic connection identity for every row at any point. -/
theorem row_coefficient_eq (conn : FibreConnection family parameter leading resultant)
    (index : Fin (2 * family.genus)) (point : Canonical) :
    let input := columnDifferential family.coefficients parameter conn.fibre conn.jet index
    let retained := (conn.bank.row index).1
    let value := conn.fibre.val.polynomial.eval point
    (input.scale * input.numerator.eval point) * value =
      (combination conn.fibre.val conn.jet (conn.rowCoordinates index)).eval point *
          value ^ (input.denominatorPairs + 1) +
        (retained.degree.specification.differential.scale *
          retained.degree.specification.differential.numerator.eval point) *
          value ^ input.denominatorPairs +
        retained.chain.exactCoefficient point * value :=
  conn.toAlgebraicFibreConnection.row_coefficient_eq index point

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
  let built := buildAlgebraicFibreConnection family parameter leading resultant
  { toAlgebraicFibreConnection := built
    periodBank := PairedPeriodBank.ofCurve built.fibre.val
    periods := riemann_period_theorem built.fibre.val }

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
      (gaussManinTransportTheorem family (.nil parameter inside)).source.curve.val.polynomial :=
  ((gaussManinConnectionTheorem family).fibre_eq parameter inside).trans
    (gaussManinTransportTheorem family (.nil parameter inside)).source.curve.property.symm

end Purelib.Curves.Hyperelliptic.GaussManin.Connection

end

public section

namespace Purelib.Curves.Hyperelliptic.GaussManin.Agreement

open Purelib.Curves.Hyperelliptic.Family
open Purelib.Curves.Hyperelliptic.GaussManin.Connection
open Purelib.Curves.Hyperelliptic.GaussManin.Transport
open Purelib.Curves.Hyperelliptic.PicardLefschetz
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Surface.CellularHomology

set_option genInjectivity false in
/-- Unified Stage-5 agreement package linking Stage-3 geometric period transport and Stage-4
Gauss–Manin connection data along an admissible parameter path in any regular hyperelliptic family.

Works uniformly for arbitrary genus `g` and both odd (`2g + 1`) and even (`2g + 2`)
degree parities, certifying shared endpoint curve ownership, exact primitives and
row uniqueness at both endpoints, symplectic homology transport and inverse, and
dual operational period transport.
-/
structure PathAgreement (family : RegularHyperellipticFamily) {start finish : Canonical}
    (path : AdmissibleParameterPath family start finish) where
  /-- Stage-3 geometric period transport along `path`. -/
  transport : TransportResult family path
  /-- Stage-4 global Gauss–Manin connection across `family`. -/
  connection : ConnectionResult family
  /-- Stage-4 connection package at the start endpoint (derived solely from `path`). -/
  startConnection : FibreConnection family start path.startLeading_nonzero path.startResultant_nonzero
  /-- Stage-4 connection package at the finish endpoint (derived solely from `path`). -/
  finishConnection : FibreConnection family finish path.finishLeading_nonzero path.finishResultant_nonzero
  /-- Start connection and start transport fibres carry the exact same specialized polynomial. -/
  start_fibre_eq : startConnection.fibre.val.polynomial = transport.source.curve.val.polynomial
  /-- Finish connection and target transport fibres carry the exact same specialized polynomial. -/
  finish_fibre_eq : finishConnection.fibre.val.polynomial = transport.target.curve.val.polynomial
  /-- Forward symplectic homology transport preserves the genus-`g` intersection pairing. -/
  preserves_intersection : ∀ (entry : Σ strands : Nat, Word strands)
      (left right : FirstHomology family.genus),
    intersection (transport.homology.cycleTransport entry left)
      (transport.homology.cycleTransport entry right) = intersection left right
  /-- Inverse symplectic homology transport preserves the genus-`g` intersection pairing. -/
  inverse_preserves_intersection : ∀ (entry : Σ strands : Nat, Word strands)
      (left right : FirstHomology family.genus),
    intersection (transport.homology.inverseCycleTransport entry left)
      (transport.homology.inverseCycleTransport entry right) = intersection left right
  /-- Left inverse law on homology `Φ⁻¹ ∘ Φ = id`. -/
  inverse_left : ∀ (entry : Σ strands : Nat, Word strands) (cycle : FirstHomology family.genus),
    transport.homology.inverseCycleTransport entry (transport.homology.cycleTransport entry cycle) = cycle
  /-- Right inverse law on homology `Φ ∘ Φ⁻¹ = id`. -/
  inverse_right : ∀ (entry : Σ strands : Nat, Word strands) (cycle : FirstHomology family.genus),
    transport.homology.cycleTransport entry (transport.homology.inverseCycleTransport entry cycle) = cycle

constructive_injectivity PathAgreement

/-- Construct the unified Stage-5 `PathAgreement` internally from any regular family and admissible path,
requiring no separate endpoint `family.region` hypotheses. -/
def pathAgreement (family : RegularHyperellipticFamily) {start finish : Canonical}
    (path : AdmissibleParameterPath family start finish) :
    PathAgreement family path :=
  let tr := gaussManinTransportTheorem family path
  let conn := gaussManinConnectionTheorem family
  let startConn := FibreConnection.ofPathStart family path
  let finishConn := FibreConnection.ofPathFinish family path
  { transport := tr
    connection := conn
    startConnection := startConn
    finishConnection := finishConn
    start_fibre_eq := startConn.fibre.property.trans tr.source.curve.property.symm
    finish_fibre_eq := finishConn.fibre.property.trans tr.target.curve.property.symm
    preserves_intersection := tr.homology.preserves_intersection
    inverse_preserves_intersection := tr.homology.inverse_preserves_intersection
    inverse_left := tr.homology.inverse_left
    inverse_right := tr.homology.inverse_right }

/-- On a stationary admissible path, `pathAgreement` certifies identical source/target curves,
identical start/finish connection polynomials, and the empty-word identity transport. -/
theorem pathAgreement_stationary (family : RegularHyperellipticFamily)
    (point : Canonical) (inside : family.region point) :
    let pkg := pathAgreement family (.nil point inside)
    pkg.transport.target.curve = pkg.transport.source.curve ∧
    pkg.transport.certifiedWord = some ⟨family.degree, []⟩ ∧
    pkg.startConnection.fibre.val.polynomial = pkg.finishConnection.fibre.val.polynomial :=
  let pkg := pathAgreement family (.nil point inside)
  let st := transport_stationary family point inside
  ⟨st.1, st.2, pkg.startConnection.fibre.property.trans pkg.finishConnection.fibre.property.symm⟩

/-- Stage-5 nodal monodromy agreement: for any simple nodal hyperelliptic family (arbitrary genus,
both parities), `picardLefschetzTheorem` certifies forward and inverse symplectic invariance,
positive/negative inversion, vanishing-cycle invariance, and orthogonal-cycle fixation on `H₁(Σ_g; ℤ)`. -/
theorem nodalMonodromy_agreement (family : SimpleNodalHyperellipticFamily)
    (cycle left right : FirstHomology family.genus) :
    let pl := picardLefschetzTheorem family
    intersection (pl.action.monodromy left) (pl.action.monodromy right) = intersection left right ∧
    intersection (pl.action.inverseMonodromy left) (pl.action.inverseMonodromy right) = intersection left right ∧
    pl.action.inverseMonodromy (pl.action.monodromy cycle) = cycle ∧
    pl.action.monodromy (pl.action.inverseMonodromy cycle) = cycle ∧
    pl.action.monodromy pl.action.vanishingCycle = pl.action.vanishingCycle ∧
    pl.action.inverseMonodromy pl.action.vanishingCycle = pl.action.vanishingCycle ∧
    (intersection cycle pl.action.vanishingCycle = 0 →
      pl.action.monodromy cycle = cycle ∧ pl.action.inverseMonodromy cycle = cycle) :=
  let pl := picardLefschetzTheorem family
  ⟨pl.invariance.preserves_intersection left right,
    pl.invariance.inverse_preserves_intersection left right,
    pl.action.inverse_left cycle,
    pl.action.inverse_right cycle,
    pl.invariance.fixes_vanishingCycle,
    pl.invariance.inverse_fixes_vanishingCycle,
    fun orth =>
      ⟨pl.invariance.fixes_complementary cycle orth, pl.invariance.inverse_fixes_complementary cycle orth⟩⟩

end Purelib.Curves.Hyperelliptic.GaussManin.Agreement

end
