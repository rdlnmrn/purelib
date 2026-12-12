module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.InverseModel
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Energy.Source
public import Purelib.Roots.Power.Mesh.EnergyLoss
public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.LossAllocation
import Purelib.Data.Vector.Dependent

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Ordinary energy loss payments on the original source bank before meshing -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.InverseModel
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy (PreparedTriangle)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Curve.RowPolynomials (BoundaryPrimitive)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {coefficients : GaussianVector curve.differentialDimension}

namespace InverseSources

/-- A single request retains the full value and derivative ceilings for one original cell.

Both readings come from the original inverse source ambient and its
fixed half-clearance. A later mesh supplies no inputs to this type.
-/
@[expose] public def EnergyRequest (rows : curve.RowPolynomials coefficients)
    (sources : InverseSources cells savedPolynomial constants ceiling)
    (cell : Fin faces.regulars.length) (requested : Rational) (floor : Nat) : Type _ :=
  let source := (sources.get cell).2.1
  let ceilings := BoundaryPrimitive.sourceCeilings rows source.ambient source.half
  (value : {bound : Rational // bound = max 0 ceilings.1}) ×
  (slope : {bound : Rational // bound = max 0 ceilings.2}) ×
    Mesh.EnergyLossRequest (faces.regularAt cell).cell.box degree value.val slope.val requested floor

namespace EnergyRequest

set_option cleanup.letToHave false in
/-- Pay an original cell from its already retained clearance and ambient, without constructing its leaf bank. -/
public def build (rows : curve.RowPolynomials coefficients)
    (sources : InverseSources cells savedPolynomial constants ceiling)
    (cell : Fin faces.regulars.length) (requested : Rational) (positive : 0 < requested) (floor : Nat) :
    EnergyRequest rows sources cell requested floor :=
  let source := (sources.get cell).2.1
  let ceilings := BoundaryPrimitive.sourceCeilings rows source.ambient source.half
  let value := ceilings.1
  let slope := ceilings.2
  let request := Mesh.EnergyLossRequest.build (faces.regularAt cell).cell.box degree (max 0 value) (max 0 slope)
    requested floor (Basic.le_max_left _ _) (Basic.le_max_left _ _) positive
  ⟨⟨max 0 value, rfl⟩, ⟨max 0 slope, rfl⟩, request⟩

variable {rows : curve.RowPolynomials coefficients}
  {sources : InverseSources cells savedPolynomial constants ceiling}
  {cell : Fin faces.regulars.length} {requested : Rational} {floor : Nat}

/-- Read the paid spatial stage of the exact original request. -/
@[expose] public def depth (paid : EnergyRequest rows sources cell requested floor) : Nat :=
  paid.2.2.2.stage

end EnergyRequest

/-- Keep every original bounded cell request and their actual maximum spatial depth. -/
@[expose] public def EnergyPayments (rows : curve.RowPolynomials coefficients)
    (sources : InverseSources cells savedPolynomial constants ceiling) (requested : Rational) (floor : Nat) : Type _ :=
  (requests : DependentVector fun cell : Fin faces.regulars.length => EnergyRequest rows sources cell requested floor) ×
    {depth : Nat // depth = requests.maximum (fun _ request => request.depth)}

namespace EnergyPayments

/-- Pay all cells of the original source bank before starting its common mesh. -/
public def build (rows : curve.RowPolynomials coefficients)
    (sources : InverseSources cells savedPolynomial constants ceiling)
    (requested : Rational) (positive : 0 < requested) (floor : Nat) : EnergyPayments rows sources requested floor :=
  let requests : DependentVector fun cell : Fin faces.regulars.length =>
      EnergyRequest rows sources cell requested floor :=
    DependentVector.ofFn fun cell => EnergyRequest.build rows sources cell requested positive floor
  ⟨requests, requests.maximum (fun _ request => request.depth), rfl⟩

variable {rows : curve.RowPolynomials coefficients}
  {sources : InverseSources cells savedPolynomial constants ceiling} {requested : Rational} {floor : Nat}

/-- Read the maximum depth of the unchanged original cell requests. -/
@[expose] public def depth (paid : EnergyPayments rows sources requested floor) : Nat := paid.2.val

/-- Every original request fits below the retained common maximum. -/
public theorem cell_depth_le (paid : EnergyPayments rows sources requested floor)
    (cell : Fin faces.regulars.length) : (paid.1.get cell).depth ≤ paid.depth :=
  (DependentVector.get_le_maximum (fun _ request => request.depth) paid.1 cell).trans_eq paid.2.property.symm

variable {polynomial : CoefficientPolynomial} {box : Box} {primitive : DensePrimitive polynomial box}
  {center reading : Canonical} {radius epsilon : Rational}

/-- Pay the original cells with shares of the actual selected child's positive energy. -/
public def ofPaidChild (rows : curve.RowPolynomials coefficients)
    (sources : InverseSources cells savedPolynomial constants ceiling)
    (child : PreparedTriangle primitive center radius epsilon reading) (floor : Nat) :
    EnergyPayments rows sources (child.lossRequest faces.regulars.length) floor :=
  let count := faces.regulars.length
  build rows sources (child.lossRequest count) (child.lossRequest_positive count) floor

end EnergyPayments
end InverseSources
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes
