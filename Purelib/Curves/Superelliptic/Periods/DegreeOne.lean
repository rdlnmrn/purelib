module

public import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Manifold
public import Purelib.Curves.Superelliptic.Differentials.Basic
public import Purelib.Geometry.Path.Gaussian.Lifted.Family
public import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix.Empty
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Vector.Basic
import Purelib.LinearAlgebra.Gaussian.QuadraticForm
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Topology.Surface.Triangulation.Preparation

/-!
# Empty-dimensional periods of the original linear curve atlas

The actual curve supplies a closed indexed atlas and its checked topology.
The original differential indices give the empty sheet-aware cycle family
and period matrices at that same dimension. The canonical matrix inverse
and normalization keep their original certified data.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib.Geometry.Path.Gaussian.Lifted.Family (PairedCycleRefinements)
open Purelib.LinearAlgebra renaming Matrix -> SquareMatrix
open Purelib.LinearAlgebra.Gaussian.QuadraticForm
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
open Purelib.Topology.Surface.Triangulation
open Charts.Infinity (LinearCharts)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}

/-- A bounded original differential index of a linear curve has no inhabitant. -/
private theorem noDifferentialIndex {curve : Curve sheets DegreeShape} [Curve.Bounds curve]
    (degree : curve.polynomial.natDegree = 1) (index : Fin curve.differentialDimension) : False :=
  (Differential.ofIndex curve index).degree_one_elim degree

/-- Materializing a family over the original differential indices yields no entries. -/
private theorem rows_empty {curve : Curve sheets DegreeShape} {Item : Type _}
    (degree : curve.polynomial.natDegree = 1)
    (read : Fin curve.differentialDimension → Item) :
    List.ofFn read = [] :=
  List.eq_nil_of_length_eq_zero
    ((Data.List.OfFn.Basic.length_ofFn (function := read)).trans
      (curve.differentialDimension_eq_zero_of_degree_one degree))

namespace Charts.Infinity.LinearCharts

variable {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- The original atlas topology and the existing finite period owners in the empty differential dimension.

The topology is the exact incidence and vertex-link data of the supplied
atlas. Both lifted cycle families and raw matrices use the same original
indices, and the normalized cache belongs to the exact A-matrix inverse.
-/
structure DegreeOnePeriods (saved : LinearCharts curve degree) where
  /-- The same checked incidence and vertex-link data of the original atlas. -/
  topology : (gluing : Gluing saved.indexed.triangulation) ×
    {orders : Purelib.Data.Vector (LinkOrder saved.indexed.triangulation) 5 // Manifold gluing orders}
  /-- The retained topology is the same preparation on the original indexed atlas. -/
  topology_eq : topology = saved.prepareTopology
  /-- The same original empty A- and B-cycle families. -/
  cycles : PairedCycleRefinements sheets curve.differentialDimension
  /-- The retained original A-period matrix. -/
  aMatrix : NamedMatrix curve.differentialDimension
  /-- The retained original B-period matrix. -/
  bMatrix : NamedMatrix curve.differentialDimension
  /-- The canonical scaled inverse of the same original A-matrix. -/
  inverse : ScaledInverseCertificate aMatrix
  /-- The original normalized period matrix at the same empty dimension. -/
  omega : NamedMatrix curve.differentialDimension
  /-- The normalized matrix reads the exact A, B, and scaled inverse owners. -/
  omega_eq : omega = normalize aMatrix bMatrix inverse

/-- Prepare the original topology and empty analytic data on the same saved linear atlas.

Both cycle and matrix families are empty by elimination of the original
differential indices. The canonical zero-size inverse and original
normalization operate on the retained A and B matrices.
-/
def prepareDegreeOnePeriods (saved : LinearCharts curve degree) : saved.DegreeOnePeriods :=
  let topology := saved.prepareTopology
  let cycles : PairedCycleRefinements sheets curve.differentialDimension :=
    ⟨fun index => (noDifferentialIndex degree index).elim, fun index => (noDifferentialIndex degree index).elim⟩
  let a : NamedMatrix curve.differentialDimension :=
    SquareMatrix.matrixOfFn fun row => (noDifferentialIndex degree row).elim
  let b := a
  let inverse := (ScalarCandidateLowerCertificate.ofEmpty a
    (curve.differentialDimension_eq_zero_of_degree_one degree)).toScaledInverseCertificate
  let omega := normalize a b inverse
  { topology := topology
    topology_eq := rfl
    cycles := cycles
    aMatrix := a
    bMatrix := b
    inverse := inverse
    omega := omega
    omega_eq := rfl }

namespace DegreeOnePeriods

variable {saved : LinearCharts curve degree} (data : saved.DegreeOnePeriods)

/-- The retained A- and B-cycle families have no entries in the original differential dimension. -/
theorem cycles_empty : List.ofFn data.cycles.aCycle = [] ∧ List.ofFn data.cycles.bCycle = [] :=
  ⟨rows_empty degree _, rows_empty degree _⟩

/-- The original named period matrices yield empty row-major channel tables.

Each table uses the existing matrix channel enumeration on the exact
retained A, B or normalized matrix.
-/
theorem matrixChannels_empty :
    PeriodData.matrixChannels data.aMatrix = [] ∧ PeriodData.matrixChannels data.bMatrix = [] ∧
      PeriodData.matrixChannels data.omega = [] := by
  have empty (matrix : NamedMatrix curve.differentialDimension) : PeriodData.matrixChannels matrix = [] :=
    congrArg (fun rows => rows.flatMap id) (rows_empty degree (fun row => List.ofFn (matrix row)))
  exact ⟨empty data.aMatrix, empty data.bMatrix, empty data.omega⟩

/-- The normalized matrix has operational symmetry at every original entry. -/
def symmetry : MatrixEquivalent data.omega (transpose data.omega) :=
  fun row _ => (noDifferentialIndex degree row).elim

/-- Every normalized sample satisfies the positive quadratic-form condition.

The nonzero premise retains an original index in the empty coefficient dimension.
-/
theorem positive_sample (vector : RationalVector curve.differentialDimension)
    (nonzero : NonzeroVector vector) (stage : Nat) :
    0 < imaginaryQuadraticForm vector (sampledMatrix data.omega stage) :=
  (noDifferentialIndex degree nonzero.index).elim

end DegreeOnePeriods

end Charts.Infinity.LinearCharts

/-- Obtain the original linear curve atlas, its topology and the corresponding empty period normalization.

The curve and its degree equation are the only inputs. The retained
atlas supplies the original face queries and ordered signed word filling.
The normalized matrix retains the curve's original differential dimension.
-/
def Curve.prepareDegreeOnePeriods (curve : Curve sheets DegreeShape) [Curve.Bounds curve]
    (degree : curve.polynomial.natDegree = 1) :
    (saved : LinearCharts curve degree) × saved.DegreeOnePeriods :=
  let saved := LinearCharts.ofCurve curve degree
  ⟨saved, saved.prepareDegreeOnePeriods⟩

/-- The degree-one curve's prepared inverse retains the unit squared-norm floor of its empty A-matrix. -/
theorem Curve.prepareDegreeOnePeriods_inverse_lowerSq (curve : Curve sheets DegreeShape) [Curve.Bounds curve]
    (degree : curve.polynomial.natDegree = 1) :
    (curve.prepareDegreeOnePeriods degree).2.inverse.scalarPossibleApart.lowerSq = 1 := (rfl)

end Purelib.Curves.Superelliptic
