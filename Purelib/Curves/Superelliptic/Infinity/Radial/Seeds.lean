module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
public import Purelib.Curves.Superelliptic.Infinity.VertexPayments
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.SourcePoint
public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank.EndpointPoints
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Trace
import Purelib.Curves.Superelliptic.Infinity.PaidVertices
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Linear
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.Parameters
import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.Curves.Superelliptic.Basic
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# Original q frames as radial seeds

The saved physical sheet supplies the retained scalar inverse. The bank
supplies the original frame, which is transported whole under the new budget.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power (Frame)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

open SourceOccurrences (ReciprocalReflection)
open SourceOccurrences.ReciprocalChordSampling (HomotopyPayment)

namespace SourcePayments

/-- The original physical zero sheet, used only to read one already retained scalar inverse cache. -/
public def zeroSheet : Fin sheets := ⟨0, neighborhoods.sheetsPositive⟩

/-- Read one actual original signed-source payment without changing its physical sheet or occurrence. -/
@[expose] public def paid (payments : SourcePayments saved initial requested)
    (source : Fin saved.sources.positions.length) (sheet : Fin sheets) :
    ComponentSampling.PaidVertices (saved := saved) (source := source)
      (coordinates := (payments.get source).1) (sheet := sheet)
      saved.radius payments.branch initial requested payments.bank.degree.val payments.bank.budget :=
  ((payments.get source).2.get sheet).values

/-- Retag one same original realization to its actual retained scalar inverse and prepare only its new budget.

The inverse is a value supplied from the H cache, not reconstructed from
an owner index. The original global q realization is scalar-transported
whole; positive-degree preparation retains it at every degree, including one.
-/
private def prepareRadialSeed
    {lower ceiling : Rational} {degree : Nat.Positive.RootDegree}
    (budget : ParameterBudget lower ceiling degree)
    (parameter external : Canonical) (read : parameter = external)
    (paid : lower ≤ normSq parameter) (bounded : normSq parameter ≤ budget.upper)
    (original : Frame.Realization parameter degree) :
    {value : HomotopyPayment.PointFibre budget external //
      value.point = parameter ∧
      ∃ same : value.point = parameter,
        (ParameterBudget.FibreAt.atValue value.fibre parameter same paid).original = original} := by
  let fibre := ParameterBudget.FibreAt.ofPositiveOriginal budget parameter paid bounded original
  let actual := HomotopyPayment.PointFibre.ofFibre budget parameter paid fibre
  let value := Eq.mp (congrArg (fun point => HomotopyPayment.PointFibre budget point) read) actual
  refine ⟨value, ?_, ?_⟩
  · cases read
    rfl
  · cases read
    refine ⟨rfl, ?_⟩
    exact (ParameterBudget.FibreAt.atValue_original fibre parameter rfl paid).trans
      (ParameterBudget.FibreAt.ofPositiveOriginal_original budget parameter paid bounded original)

/-- The same original q frame and actual cached scalar inverse at one native perimeter position. -/
@[expose] public def RadialSeed
    (payments : SourcePayments saved initial requested)
    (reflection : ReciprocalReflection saved.occurrences)
    (budget : ParameterBudget reflection.floor reflection.ceiling payments.bank.degree.val)
    (index : Fin saved.sources.keys.length) : Type _ :=
  let source := ReciprocalReflection.sourceAt index
  let inverse : Canonical := (payments.paid source
    (zeroSheet (curve := curve) (neighborhoods := neighborhoods))).sourceParameter
  have inverseRead : inverse = ((saved.occurrences.get source).point 0)⁻¹ :=
    (payments.paid source
      (zeroSheet (curve := curve) (neighborhoods := neighborhoods))).sourceParameter_eq
  let raw := payments.bank.original.get index
  let pointRead := Fibres.ParameterBank.source_point_eq curve prepared charts rows retained payments.bank source
  let scalarRead : raw.1.val⁻¹ = inverse :=
    (congrArg (fun point : Canonical => point⁻¹) pointRead).trans inverseRead.symm
  let original := Eq.mp (congrArg (fun point => Frame.Realization point payments.bank.degree.val) scalarRead)
    (payments.bank.get index).1.original
  {value : HomotopyPayment.PointFibre budget (((saved.occurrences.get source).point 0)⁻¹) //
    value.point = inverse ∧
      ∃ same : value.point = inverse,
        (ParameterBudget.FibreAt.atValue value.fibre inverse same
          (value.lower_bound.trans_eq (congrArg normSq same))).original = original}

namespace RadialSeed

/-- Prepare one original radial seed from the supplied retained owners and common budget.

The scalar inverse and original q realization are read from the same
payment bank. Reflection bounds pay only the distinct radial preparation;
the complete original realization is passed as a value to that factory.
-/
public def prepare (payments : SourcePayments saved initial requested)
    (reflection : ReciprocalReflection saved.occurrences)
    (budget : ParameterBudget reflection.floor reflection.ceiling payments.bank.degree.val)
    (index : Fin saved.sources.keys.length) : RadialSeed payments reflection budget index := by
  let source := ReciprocalReflection.sourceAt index
  let inverse : Canonical := (payments.paid source
    (zeroSheet (curve := curve) (neighborhoods := neighborhoods))).sourceParameter
  have inverseRead : inverse = ((saved.occurrences.get source).point 0)⁻¹ :=
    (payments.paid source
      (zeroSheet (curve := curve) (neighborhoods := neighborhoods))).sourceParameter_eq
  let raw := payments.bank.original.get index
  have sourceRead := Fibres.ParameterBank.source_point_eq curve prepared charts rows retained payments.bank source
  have scalarRead : raw.1.val⁻¹ = inverse :=
    (congrArg (fun point : Canonical => point⁻¹) sourceRead).trans inverseRead.symm
  let original := Eq.mp (congrArg (fun point => Frame.Realization point payments.bank.degree.val) scalarRead)
    (payments.bank.get index).1.original
  have bounds := reflection.bounds source (time := 0) (mix := 0)
    (by constructor <;> decide) (by constructor <;> decide)
  have pointRead := (congrArg normSq (reflection.source source 0)).trans (congrArg normSq inverseRead.symm)
  have lower : reflection.floor ≤ normSq inverse := bounds.1.trans_eq pointRead
  have upper : normSq inverse ≤ budget.upper :=
    (pointRead.symm.trans_le bounds.2).trans_eq budget.upper_eq.symm
  exact (prepareRadialSeed budget inverse _ inverseRead lower upper original :
    RadialSeed payments reflection budget index)
end RadialSeed

end SourcePayments

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
