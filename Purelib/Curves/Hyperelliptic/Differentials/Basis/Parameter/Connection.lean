module

public import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.OddColumn
public import Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter.PrimitivePath
public import Purelib.Curves.Hyperelliptic.Preparation.Fibre
public import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Dense.Basic

open Purelib.Data.Rat (AccuracyRequest)
/-! # The complete finite parameter connection on a retained hyperelliptic fibre

Each row is the derivative of the original column with that index. The
fibre chooses its actual degree parity. The same stored successful
reduction supplies the coordinate row and its two exact primitives.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve HyperellipticDegreeShape)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.InfinityCoefficients (Jet)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Basic (OddPowerDifferential)
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Derivative
open Purelib.Curves.Hyperelliptic.Differentials.OddPower.Reduction (Preparation)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic.DensePolynomial
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)
open Purelib.Riemann.Paths
open Purelib.Riemann.Paths.OwnerTraceReadings (Owner OwnerJoin)

variable {genus : Nat} (family : GaussianBivariate) (parameter : Canonical)
    (fibre : Parameter.Fibre (genus := genus) family parameter) (jet : Jet fibre.val)

/-- Build the row representative from one original retained degree case. -/
private def columnFamilyAt (index : Fin (2 * genus)) :
    HyperellipticDegreeShape fibre.val.polynomial genus → GaussianBivariate
  | .odd _ => oddColumnFamily index
  | .even _ => evenColumnFamily family parameter fibre.val jet index

/-- Read the actual parity-dependent representative of one original column at the retained parameter. -/
def columnFamily (index : Fin (2 * genus)) : GaussianBivariate :=
  columnFamilyAt family parameter fibre jet index fibre.val.degreeShape

/-- The selected representative recovers the original canonical column on this fibre. -/
theorem columnFamily_value (index : Fin (2 * genus)) :
    (Bivariate.Specialization.atInner parameter (columnFamily family parameter fibre jet index)).normalize =
      column fibre.val jet index := by
  cases shape : fibre.val.degreeShape with
  | odd degree =>
      rw [columnFamily, shape, columnFamilyAt, oddColumnFamily_value fibre.val degree jet index parameter,
        column, shape, normalize_normalize]
  | even degree =>
      rw [columnFamily, shape, columnFamilyAt]
      exact evenColumnFamily_column family parameter fibre.val degree jet index

/-- On an original odd fibre, the selected column representative is the same fixed original numerator family. -/
theorem columnFamily_odd (index : Fin (2 * genus))
    (degree : fibre.val.polynomial.natDegree = 2 * genus + 1) :
    columnFamily family parameter fibre jet index = oddColumnFamily index := by
  cases shape : fibre.val.degreeShape with
  | odd _ => rewrite [columnFamily, shape, columnFamilyAt]; rfl
  | even even =>
      exact False.elim ((Nat.ne_of_lt (Nat.lt_succ_self (2 * genus + 1))) (degree.symm.trans even))

/-- On an original even fibre, the selected column is the same moving corrected numerator family. -/
theorem columnFamily_even (index : Fin (2 * genus))
    (degree : fibre.val.polynomial.natDegree = 2 * genus + 2) :
    columnFamily family parameter fibre jet index = evenColumnFamily family parameter fibre.val jet index := by
  cases shape : fibre.val.degreeShape with
  | odd odd =>
      exact False.elim ((Nat.ne_of_lt (Nat.lt_succ_self (2 * genus + 1))) (odd.symm.trans degree))
  | even _ => rewrite [columnFamily, shape, columnFamilyAt]; rfl

/-- The even correction requires the original head coefficient to survive specialization at this parameter. -/
abbrev EvenLeading :=
  fibre.val.polynomial.natDegree = 2 * genus + 2 → (family.coeffs.headD 0).eval parameter ≠ 0

/-- The denominator-cleared derivative of the original unit-scale column. -/
abbrev columnDifferential (index : Fin (2 * genus)) : OddPowerDifferential fibre.val.polynomial :=
  Parameter.differential family parameter fibre (columnFamily family parameter fibre jet index) 0 1

variable (preparation : Preparation fibre.val.polynomial fibre.val.squarefree)

/-- One connection row retains the original column's exact primitives and its actual successful coordinates. -/
abbrev ConnectionRow (index : Fin (2 * genus)) :=
  CoordinateReduction fibre.val jet preparation (columnDifferential family parameter fibre jet index)

namespace ConnectionRow

variable (leading : EvenLeading family parameter fibre) (index : Fin (2 * genus))

/-- Apply the original column factory at the explicit retained degree case. -/
private def atShape (shape : HyperellipticDegreeShape fibre.val.polynomial genus) :
    CoordinateReduction fibre.val jet preparation
      (Parameter.differential family parameter fibre (columnFamilyAt family parameter fibre jet index shape) 0 1) :=
  match shape with
  | .odd degree => ofOddColumn family parameter fibre jet index 1 degree preparation
  | .even degree => ofEvenColumn family parameter fibre jet index degree (leading degree) preparation 1

/-- Use the original named column factory chosen by the retained fibre's actual degree parity. -/
def build : ConnectionRow family parameter fibre jet preparation index :=
  atShape family parameter fibre jet preparation leading index fibre.val.degreeShape

/-- Equal retained degree cases have the same original column reduction under the corresponding type indices. -/
private theorem atShape_heq {first last : HyperellipticDegreeShape fibre.val.polynomial genus}
    (same : first = last) :
    HEq (atShape family parameter fibre jet preparation leading index first)
      (atShape family parameter fibre jet preparation leading index last) := by
  cases same
  rfl

/-- The odd row reads back the literal original odd-column factory. -/
theorem build_odd {degree : fibre.val.polynomial.natDegree = 2 * genus + 1}
    (shape : fibre.val.degreeShape = .odd degree) :
    HEq (build family parameter fibre jet preparation leading index)
      (ofOddColumn family parameter fibre jet index 1 degree preparation) :=
  atShape_heq family parameter fibre jet preparation leading index shape

/-- The even row reads back the literal original corrected-column factory. -/
theorem build_even {degree : fibre.val.polynomial.natDegree = 2 * genus + 2}
    (shape : fibre.val.degreeShape = .even degree) :
    HEq (build family parameter fibre jet preparation leading index)
      (ofEvenColumn family parameter fibre jet index degree (leading degree) preparation 1) :=
  atShape_heq family parameter fibre jet preparation leading index shape

end ConnectionRow

/-- Each original index retains its complete exact row and the readback from the same original factory. -/
abbrev ConnectionBank (leading : EvenLeading family parameter fibre) :=
  {rows : DependentVector (fun index : Fin (2 * genus) => ConnectionRow family parameter fibre jet preparation index) //
    ∀ index, rows.get index = ConnectionRow.build family parameter fibre jet preparation leading index}

namespace ConnectionBank

/-- Prepare every original basis row in order with one shared jet and squarefree preparation. -/
def build (leading : EvenLeading family parameter fibre) :
    ConnectionBank family parameter fibre jet preparation leading :=
  let entries := ConnectionRow.build family parameter fibre jet preparation leading
  ⟨DependentVector.ofFn entries, DependentVector.ofFn_get entries⟩

variable {family parameter fibre jet preparation}
    {leading : EvenLeading family parameter fibre}
    (bank : ConnectionBank family parameter fibre jet preparation leading)

/-- Look up the literal stored row at the original index. -/
@[expose] def row (index : Fin (2 * genus)) : ConnectionRow family parameter fibre jet preparation index :=
  bank.val.get index

/-- Every bounded original index reads the same full original factory output. -/
theorem row_eq (index : Fin (2 * genus)) :
    bank.row index = ConnectionRow.build family parameter fibre jet preparation leading index :=
  bank.property index

/-- The actual stored odd row reads back the same original odd-column factory. -/
theorem row_odd (index : Fin (2 * genus)) {degree : fibre.val.polynomial.natDegree = 2 * genus + 1}
    (shape : fibre.val.degreeShape = .odd degree) :
    HEq (bank.row index) (ofOddColumn family parameter fibre jet index 1 degree preparation) :=
  (heq_of_eq (bank.row_eq index)).trans (ConnectionRow.build_odd family parameter fibre jet preparation leading index
    shape)

/-- The actual stored even row reads back the same original corrected-column factory. -/
theorem row_even (index : Fin (2 * genus)) {degree : fibre.val.polynomial.natDegree = 2 * genus + 2}
    (shape : fibre.val.degreeShape = .even degree) :
    HEq (bank.row index) (ofEvenColumn family parameter fibre jet index degree (leading degree) preparation 1) :=
  (heq_of_eq (bank.row_eq index)).trans (ConnectionRow.build_even family parameter fibre jet preparation leading index
    shape)

/-- The stored coefficients of the derivative at the original row index. -/
def coordinates (index : Fin (2 * genus)) : Purelib.Data.Vector Canonical (2 * genus) :=
  (bank.row index).2.val.val

/-- The coordinate vector is the literal successful coordinate witness of the stored reduction. -/
theorem coordinates_eq (index : Fin (2 * genus)) :
    bank.coordinates index = (bank.row index).2.val.val := (rfl)

/-- The connection matrix entry uses the derivative row index followed by the original basis column index. -/
def coefficient (rowIndex columnIndex : Fin (2 * genus)) : Canonical :=
  (bank.coordinates rowIndex) columnIndex

/-- Read both actual exact primitives from the same retained row. -/
def primitives (index : Fin (2 * genus)) :
    OddPowerDifferential fibre.val.polynomial × OddPowerDifferential fibre.val.polynomial :=
  let retained := (bank.row index).1
  ⟨retained.1.1.primitive, retained.2.1.val.primitive⟩

/-- Both stored primitives retain the exact formal derivatives of that same connection row. -/
theorem primitives_exact (index : Fin (2 * genus)) :
    let original := bank.primitives index
    let retained := (bank.row index).1
    original.1.denominatorPairs = 0 ∧ original.2.denominatorPairs = 0 ∧
      original.1.coefficient.derivative.Equal retained.1.1.specification.differential.coefficient ∧
      original.2.coefficient.derivative.Equal retained.2.1.val.specification.differential.coefficient :=
  Reduced.exactPrimitive_certificates (bank.row index).1

/-- The actual connection row has the existing finite coefficient identity on this same fibre. -/
theorem row_coefficient_eq (index : Fin (2 * genus)) (point : Canonical) :
    let input := columnDifferential family parameter fibre jet index
    let retained := (bank.row index).1
    let value := fibre.val.polynomial.eval point
    (input.scale * input.numerator.eval point) * value =
      (combination fibre.val jet (bank.coordinates index)).eval point * value ^ (input.denominatorPairs + 1) +
        (retained.2.1.val.specification.differential.scale *
          retained.2.1.val.specification.differential.numerator.eval point) * value ^ input.denominatorPairs +
        retained.1.exactCoefficient point * value :=
  Parameter.coefficient_eq fibre.val jet preparation (columnDifferential family parameter fibre jet index)
    (bank.row index).1 (bank.row index).2.val point

variable {base : Canonical} {start finish : Owner (fibre.val.polynomial.eval base)}
    (path : OwnerTracePath.OwnerPath fibre.val.polynomial base start base finish)
    (join : OwnerJoin finish start) (request : Fin (2 * genus) → AccuracyRequest)

/-- Observe both exact primitives of every original row on the same retained returning owner path.

Each row consumes its stored algebraic reduction and its own request.
The original closing join belongs to the path, independently of the row.
-/
def observePrimitives :
    DependentVector (fun index : Fin (2 * genus) =>
      Reduced.PrimitiveObservations (bank.row index).1 path join (request index)) :=
  DependentVector.ofFn (fun index => Reduced.observePrimitives (bank.row index).1 path join (request index))

/-- Read the original exact observation at every original bounded row index. -/
theorem observePrimitives_get (index : Fin (2 * genus)) :
    (bank.observePrimitives path join request).get index =
      Reduced.observePrimitives (bank.row index).1 path join (request index) :=
  DependentVector.ofFn_get _ index

end ConnectionBank

/-- Prepare the bank directly from the original leading and resultant certificates at a regular fibre.

The exact specialization, shared jet and squarefree reduction preparation
are constructed once and returned with the complete original row bank.
-/
def ConnectionBank.ofRegularSpecialization (family : GaussianBivariate)
    (degree : family.coeffs.length - 1 = 2 * genus + 1 ∨ family.coeffs.length - 1 = 2 * genus + 2)
    (parameter : Canonical) (leading : (family.coeffs.headD 0).eval parameter ≠ 0)
    (resultant : (Bivariate.Resultant.derivativeResultant family (family.coeffs.length - 1)).eval parameter ≠ 0) :
    (fibre : Parameter.Fibre (genus := genus) family parameter) ×
    (jet : Jet fibre.val) ×
    (preparation : Preparation fibre.val.polynomial fibre.val.squarefree) ×
    ConnectionBank family parameter fibre jet preparation (fun _ => leading) :=
  let fibre := HyperellipticCurve.ofRegularSpecialization family degree parameter leading resultant
  let jet := InfinityCoefficients.prepare fibre.val
  let preparation := Preparation.build fibre.val.polynomial fibre.val.squarefree
  let bank := ConnectionBank.build family parameter fibre jet preparation (fun _ => leading)
  ⟨fibre, jet, preparation, bank⟩

end Purelib.Curves.Hyperelliptic.Differentials.Basis.Parameter

end
