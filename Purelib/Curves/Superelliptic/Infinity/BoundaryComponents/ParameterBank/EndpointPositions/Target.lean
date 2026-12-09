module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.RowHeader
public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.EndpointTables
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointPositions
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Transport
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.Parameters
import Purelib.Curves.Superelliptic.Infinity.FibreMatching
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Mesh.Transport

/-!
# Target endpoint positions of retained parameter rows

The target Point reads the original successor row and its physical finish
table at the sheet selected by the actual signed matching.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open OuterRadius
open OuterRadius.ReciprocalInputs
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

section RowEndpointComponents

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {requested : Nat}

namespace Fibres

variable (curve prepared charts rows retained)

/-- An actual target Point reads the position and component of its identical retained raw-row table.

Only the original scalar payment equation transports the whole Point.
Its retained header invariant becomes homogeneous equality before the
original parameter branch is eliminated in this proof. Both branches
use the supplied complete physical table and cached realization; no
Point, root, table, q fibre or comparison is prepared.
-/
public theorem target_position_of_row
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (index : Fin saved.sources.keys.length) (raw : BoundaryGrid.Fibre saved index requested)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree.val)
    (lower : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq raw.1.val⁻¹)
    (data : ParameterRow index raw degree budget lower)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (point_eq : raw.1.val = (saved.occurrences.get source).point 1)
    (entry : ComponentPoint saved saved.radius.payment source coordinates sheet requested
      ⟨1, by constructor <;> decide⟩)
    (owned : HEq (ComponentPoint.cacheHeader entry)
      (headerOfRow curve prepared charts rows retained saved index raw degree budget lower data
        source ⟨1, by constructor <;> decide⟩ point_eq))
    {member : raw.1.val ∈ (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices.coordinates}
    (table : OuterRadius.FibreAt.Table raw.2
      (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices
      (saved.realized.vertices.2.2.get (saved.occurrences.get source).face) member) :
    let selected := Fibre.tablePosition raw source table
      ((Mesh.EdgeBank.signedMatching (saved.occurrences.get source).entry.1
        (saved.occurrences.get source).entry.2).forward sheet)
    entry.position.val = selected ∧ entry.component = selected.1 := by
  let point : Canonical := raw.1.val
  let matching : saved.payment.Parameters raw.1.val raw.1.property.2 requested → Type _ :=
    (fun {family : saved.payment.Parameters raw.1.val raw.1.property.2 requested → Type _}
      (_original : Sigma family) => family) raw.2
  let rawAt (parameters : saved.payment.Parameters raw.1.val raw.1.property.2 requested)
      (matched : matching parameters) : BoundaryGrid.Fibre saved index requested :=
    ⟨raw.1, parameters, matched⟩
  let dataAt (parameters : saved.payment.Parameters raw.1.val raw.1.property.2 requested)
      (fibre : ParameterBudget.FibreAt budget raw.1.val⁻¹ lower) : Type _ :=
    @ParameterData sheets curve prepared charts coefficients rows start retained requested
      saved.radius.extraWidths saved.payment point raw.1.property.2 parameters degree
      saved.framed.bank.ambient.normSqBound⁻¹ (saved.framed.bank.radius ^ 2)⁻¹ budget lower fibre
  let headerAt (parameters : saved.payment.Parameters raw.1.val raw.1.property.2 requested)
      (matched : matching parameters) (fibre : ParameterBudget.FibreAt budget raw.1.val⁻¹ lower)
      (actual : dataAt parameters fibre) :
      ComponentPoint.CacheHeader saved saved.payment source requested ⟨1, by constructor <;> decide⟩ :=
    headerOfRow curve prepared charts rows retained saved index (rawAt parameters matched)
      degree budget lower ⟨fibre, actual⟩ source ⟨1, by constructor <;> decide⟩ point_eq
  let owns (parameters : saved.payment.Parameters raw.1.val raw.1.property.2 requested)
      (matched : matching parameters) (fibre : ParameterBudget.FibreAt budget raw.1.val⁻¹ lower)
      (actual : dataAt parameters fibre) : Prop :=
    HEq (ComponentPoint.cacheHeader entry) (headerAt parameters matched fibre actual)
  let tableAt (parameters : saved.payment.Parameters raw.1.val raw.1.property.2 requested)
      (matched : matching parameters) : Type 2 :=
    OuterRadius.FibreAt.Table (⟨parameters, matched⟩ :
      OuterRadius.FibreAt saved.payment raw.1.val raw.1.property.2 requested)
      (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices
      (saved.realized.vertices.2.2.get (saved.occurrences.get source).face) member
  let positioned (parameters : saved.payment.Parameters raw.1.val raw.1.property.2 requested)
      (matched : matching parameters) (actualTable : tableAt parameters matched) : Prop :=
    let selected := Fibre.tablePosition (rawAt parameters matched) source actualTable
      ((Mesh.EdgeBank.signedMatching (saved.occurrences.get source).entry.1
        (saved.occurrences.get source).entry.2).forward sheet)
    entry.position.val = selected ∧ entry.component = selected.1
  exact PSum.casesOn (motive := fun parameters =>
      (matched : matching parameters) →
      (fibre : ParameterBudget.FibreAt budget raw.1.val⁻¹ lower) →
      (actual : dataAt parameters fibre) →
      owns parameters matched fibre actual →
      (actualTable : tableAt parameters matched) →
      positioned parameters matched actualTable) raw.2.1
    (fun reciprocal =>
      PSigma.casesOn (motive := fun reciprocal =>
          (matched : matching (PSum.inl reciprocal)) →
          (fibre : ParameterBudget.FibreAt budget raw.1.val⁻¹ lower) →
          (actual : dataAt (PSum.inl reciprocal) fibre) →
          owns (PSum.inl reciprocal) matched fibre actual →
          (actualTable : tableAt (PSum.inl reciprocal) matched) →
          positioned (PSum.inl reciprocal) matched actualTable) reciprocal
        (fun one inputs matched fibre entries owned actualTable => by
          let transported := ComponentPoint.atPayment saved.payment_eq.symm entry
          have componentRead := ComponentPoint.atPayment_component saved.payment_eq.symm entry
          have positionRead := ComponentPoint.atPayment_position saved.payment_eq.symm entry
          have headerRead := ComponentPoint.atPayment_cacheHeader saved.payment_eq.symm entry
          have exactHeader := eq_of_heq (HEq.trans headerRead owned)
          have selected := ComponentPoint.target_position_of_header transported
            (headerAt (PSum.inl ⟨one, inputs⟩) matched fibre entries) exactHeader actualTable
          exact ⟨positionRead.symm.trans selected.1, componentRead.symm.trans selected.2⟩))
    (fun higherParameters =>
      PSigma.casesOn (motive := fun higherParameters =>
          (matched : matching (PSum.inr higherParameters)) →
          (fibre : ParameterBudget.FibreAt budget raw.1.val⁻¹ lower) →
          (actual : dataAt (PSum.inr higherParameters) fibre) →
          owns (PSum.inr higherParameters) matched fibre actual →
          (actualTable : tableAt (PSum.inr higherParameters) matched) →
          positioned (PSum.inr higherParameters) matched actualTable) higherParameters
        (fun two rootInputs =>
          Sigma.casesOn (motive := fun rootInputs =>
              (matched : matching (PSum.inr ⟨two, rootInputs⟩)) →
              (fibre : ParameterBudget.FibreAt budget raw.1.val⁻¹ lower) →
              (actual : dataAt (PSum.inr ⟨two, rootInputs⟩) fibre) →
              owns (PSum.inr ⟨two, rootInputs⟩) matched fibre actual →
              (actualTable : tableAt (PSum.inr ⟨two, rootInputs⟩) matched) →
              positioned (PSum.inr ⟨two, rootInputs⟩) matched actualTable) rootInputs
            (fun roots inputs matched fibre actual owned actualTable => by
              let transported := ComponentPoint.atPayment saved.payment_eq.symm entry
              have componentRead := ComponentPoint.atPayment_component saved.payment_eq.symm entry
              have positionRead := ComponentPoint.atPayment_position saved.payment_eq.symm entry
              have headerRead := ComponentPoint.atPayment_cacheHeader saved.payment_eq.symm entry
              have exactHeader := eq_of_heq (HEq.trans headerRead owned)
              have selected := ComponentPoint.target_position_of_header transported
                (headerAt (PSum.inr ⟨two, roots, inputs⟩) matched fibre actual) exactHeader actualTable
              exact ⟨positionRead.symm.trans selected.1, componentRead.symm.trans selected.2⟩)))
    raw.2.2 data.1 data.2 owned table

end Fibres

end RowEndpointComponents

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
