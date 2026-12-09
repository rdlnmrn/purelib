module

public import Purelib.Curves.Superelliptic.Infinity.Radial
import Purelib.Curves.Superelliptic.Infinity.Radial.Seeds
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.SourcePoint
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Word
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank.EndpointPoints
import Purelib.Curves.Superelliptic.Infinity.Parameters
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Trace
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# Original frames of retained radial source seeds

The original depth pays every retained physical sheet. At either endpoint
the same stored seed carries the complete original parameter-bank frame
through its scalar transport.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power (Frame)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section RadialScalarOriginals

open SourceOccurrences.ReciprocalChordSampling (HomotopyPayment)

namespace SourcePayments

/-- Two scalar transports to the same retained point determine the same whole original frame at any later point. -/
private theorem frame_transport_common
    {degree : Nat.Positive.RootDegree} {firstPoint lastPoint commonPoint targetPoint : Canonical}
    (first : Frame.Realization firstPoint degree) (last : Frame.Realization lastPoint degree)
    (firstRead : firstPoint = commonPoint) (lastRead : lastPoint = commonPoint)
    (same : Eq.mp (congrArg (fun point => Frame.Realization point degree) firstRead) first =
      Eq.mp (congrArg (fun point => Frame.Realization point degree) lastRead) last)
    (targetRead : lastPoint = targetPoint) (pointRead : firstPoint = targetPoint) :
    Eq.mp (congrArg (fun point => Frame.Realization point degree) pointRead) first =
      Eq.mp (congrArg (fun point => Frame.Realization point degree) targetRead) last := by
  cases firstRead
  cases lastRead
  cases targetRead
  exact same

end SourcePayments

end RadialScalarOriginals

section SourceRadialSeedFrames

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

open SourceOccurrences (ReciprocalReflection)
open SourceOccurrences.ReciprocalChordSampling (HomotopyPayment)

namespace SourcePayments.Radial

variable {payments : SourcePayments saved initial requested}

/-- The supplied first vector retains the same complete original radial seeds. -/
private theorem first_eq (radial : Radial payments) (index : Fin saved.sources.keys.length) :
    radial.first.get index = (radial.seeds.get index).val := radial.first_read index

/-- Every actual original physical sheet contributes to its retained new radial floor. -/
public theorem required_lower (radial : Radial payments) (index : Fin saved.sources.keys.length)
    (sheet : Fin sheets) : ComponentSampling.PaidVertices.depth saved.radius payments.branch
      (payments.paid (ReciprocalReflection.sourceAt index) sheet) ≤ radial.required.get index :=
  radial.required_read index sheet

/-- An actual radial seed retains the same complete original global q realization at every scalar endpoint view.

The stored seed equation is at its retained H inverse value. The two
scalar point equations transport that same complete original realization
to the requested endpoint; neither budget nor prepared frame is cast.
-/
public theorem seed_original (radial : Radial payments) (index : Fin saved.sources.keys.length)
    (parameter : Canonical) (rawRead : (payments.bank.original.get index).1.val⁻¹ = parameter)
    (pointRead : (radial.first.get index).point = parameter)
    (paid : radial.reflection.floor ≤ normSq parameter) :
    ((radial.first.get index).atValue parameter pointRead paid).original =
      (ParameterBudget.FibreAt.atValue (payments.bank.get index).1 parameter rawRead
        ((Fibres.parameter_lower payments.bank.original index).trans_eq (congrArg normSq rawRead))).original := by
  let source := ReciprocalReflection.sourceAt index
  let inverse : Canonical := (payments.paid source
    (zeroSheet (curve := curve) (neighborhoods := neighborhoods))).sourceParameter
  have inverseRead : inverse = ((saved.occurrences.get source).point 0)⁻¹ :=
    (payments.paid source
      (zeroSheet (curve := curve) (neighborhoods := neighborhoods))).sourceParameter_eq
  let actual := radial.seeds.get index
  let raw := payments.bank.original.get index
  have scalarRead : raw.1.val⁻¹ = inverse :=
    (congrArg (fun point : Canonical => point⁻¹)
      (Fibres.ParameterBank.source_point_eq curve prepared charts rows retained payments.bank source)).trans
        inverseRead.symm
  have externalRead : ((saved.occurrences.get source).point 0)⁻¹ = parameter :=
    (congrArg (fun point : Canonical => point⁻¹)
      (Fibres.ParameterBank.source_point_eq curve prepared charts rows retained payments.bank source)).symm.trans
        rawRead
  have actualRead : actual.val.point = parameter :=
    (congrArg HomotopyPayment.PointFibre.point (radial.first_eq index)).symm.trans pointRead
  exact Exists.elim
    (α := actual.val.point = inverse)
    (p := fun same : actual.val.point = inverse =>
      (ParameterBudget.FibreAt.atValue actual.val.fibre inverse same
        (actual.val.lower_bound.trans_eq (congrArg normSq same))).original =
      Eq.mp (congrArg (fun point : Canonical => Frame.Realization point payments.bank.degree.val) scalarRead)
        (payments.bank.get index).1.original)
    (b :=
      ((radial.first.get index).atValue parameter pointRead paid).original =
        (ParameterBudget.FibreAt.atValue (payments.bank.get index).1 parameter rawRead
          ((Fibres.parameter_lower payments.bank.original index).trans_eq (congrArg normSq rawRead))).original)
    actual.property.2 (fun same owned => by
      have retained := ParameterBudget.FibreAt.atValue_original actual.val.fibre inverse same
        (actual.val.lower_bound.trans_eq (congrArg normSq same))
      have sameFrame := retained.symm.trans owned
      have transported := frame_transport_common actual.val.fibre.original (payments.bank.get index).1.original
        same scalarRead sameFrame rawRead actualRead
      have actualOriginal := HomotopyPayment.PointFibre.atValue_original actual.val parameter actualRead paid
      have rawOriginal := ParameterBudget.FibreAt.atValue_original (payments.bank.get index).1 parameter rawRead
        ((Fibres.parameter_lower payments.bank.original index).trans_eq (congrArg normSq rawRead))
      have firstRead := congrArg
        (fun value : HomotopyPayment.PointFibre radial.budget (((saved.occurrences.get source).point 0)⁻¹) =>
          (value.atValue parameter (value.point_eq.trans externalRead) paid).original) (radial.first_eq index)
      exact firstRead.trans (actualOriginal.trans (transported.trans rawOriginal.symm)))

end SourcePayments.Radial

end SourceRadialSeedFrames

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
