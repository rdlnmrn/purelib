module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.RowHeader
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.LinearAlgebra.Gaussian.Energy

/-! Frame identities of the supplied native parameter row. -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power (Frame)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {requested : Nat}

namespace Fibres

universe u v w s r

/-- A proposition holding for both branches holds after the original dependent sum lookup. -/
private theorem psum_property {A : Sort u} {B : Sort v}
    {First : PSum A B → Sort w} {Second : PSum A B → Sort s} {Result : Sort r}
    (choice : PSum A B) (first : First choice) (second : Second choice)
    (left : ∀ a, First (.inl a) → Second (.inl a) → Result)
    (right : ∀ b, First (.inr b) → Second (.inr b) → Result)
    (property : Result → Prop)
    (leftRead : ∀ a data paid, property (left a data paid))
    (rightRead : ∀ b data paid, property (right b data paid)) :
    property (PSum.casesOn (motive := fun choice => First choice → Second choice → Result)
      choice left right first second) := by
  cases choice with
  | inl a => exact leftRead a first second
  | inr b => exact rightRead b first second

/-- A proposition holding for each index pair holds after the dependent pair lookup. -/
private theorem psigma_property {A : Sort u} {B : A → Sort v}
    {First : PSigma B → Sort w} {Second : PSigma B → Sort s} {Result : Sort r}
    (choice : PSigma B) (first : First choice) (second : Second choice)
    (branch : ∀ a b, First ⟨a, b⟩ → Second ⟨a, b⟩ → Result)
    (property : Result → Prop) (read : ∀ a b data paid, property (branch a b data paid)) :
    property (PSigma.casesOn (motive := fun choice => First choice → Second choice → Result)
      choice branch first second) := by
  cases choice with
  | mk a b => exact read a b first second

/-- A proposition holding for each index pair holds after the dependent pair lookup. -/
private theorem sigma_property {A : Type u} {B : A → Type v}
    {First : Sigma B → Sort w} {Second : Sigma B → Sort s} {Result : Sort r}
    (choice : Sigma B) (first : First choice) (second : Second choice)
    (branch : ∀ a b, First ⟨a, b⟩ → Second ⟨a, b⟩ → Result)
    (property : Result → Prop) (read : ∀ a b data paid, property (branch a b data paid)) :
    property (Sigma.casesOn (motive := fun choice => First choice → Second choice → Result)
      choice branch first second) := by
  cases choice with
  | mk a b => exact read a b first second

/-- A retained equality after transport identifies the original values heterogeneously. -/
private theorem heq_of_cast_read {Index : Sort u} {Family : Index → Sort v}
    {source target : Index} {actual : Family source} {original : Family target}
    (read : ∃ own : source = target, original = Eq.mp (congrArg Family own) actual) : HEq actual original := by
  obtain ⟨own, same⟩ := read
  cases own
  exact heq_of_eq same.symm

/-- The supplied row header and its retained q fibre project the same whole original frame.

The higher-power case uses the degree transport stored with the original
realization. The reciprocal case projects its q fibre directly.
-/
public theorem headerOfRow_original_heq
    (index : Fin saved.sources.keys.length) (raw : BoundaryGrid.Fibre saved index requested)
    (commonDegree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ commonDegree.val)
    (lower : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq raw.1.val⁻¹)
    (data : ParameterRow index raw commonDegree budget lower)
    (source : Fin saved.sources.positions.length) (endpoint : Subdivision.Endpoint)
    (pointRead : raw.1.val = (saved.occurrences.get source).point endpoint.parameter) :
    HEq (headerOfRow curve prepared charts rows retained saved index raw commonDegree budget lower data
      source endpoint pointRead).original data.1.original := by
  let fibre : ParameterRow.Fibre raw budget lower := data.1
  let headerPoint : ComponentPoint.Point saved saved.payment source endpoint :=
    ⟨raw.1.val, pointRead, raw.1.property.2⟩
  let reads (header : ComponentPoint.CacheHeader saved saved.payment source requested endpoint) : Prop :=
    HEq header.original fibre.original
  let dataFor (parameters : saved.payment.Parameters raw.1.val raw.1.property.2 requested) : Type _ :=
    ParameterRow.Data raw parameters commonDegree budget lower fibre
  let linear (one : curve.infinityBasePower = 1)
      (inputs : saved.payment.ReciprocalInputs raw.1.val raw.1.property.2 one)
      (matched : ParameterRow.Matching raw (PSum.inl ⟨one, inputs⟩))
      (entries : dataFor (PSum.inl ⟨one, inputs⟩)) :
      ComponentPoint.CacheHeader saved saved.payment source requested endpoint :=
    ComponentPoint.CacheHeader.ofData (requested := requested)
      headerPoint (PSum.inl ⟨one, commonDegree⟩) (ULift.up inputs) matched
      (ComponentPoint.Realization.ofReciprocal (requested := requested)
        headerPoint one inputs commonDegree budget lower fibre entries)
  let higherBranch (two : 2 ≤ saved.payment.power.val)
      (roots : saved.payment.ParameterRoots raw.1.val raw.1.property.2 requested) (inputs : roots.Inputs)
      (matched : ParameterRow.Matching raw (PSum.inr ⟨two, roots, inputs⟩))
      (actual : dataFor (PSum.inr ⟨two, roots, inputs⟩)) :
      ComponentPoint.CacheHeader saved saved.payment source requested endpoint :=
    ComponentPoint.CacheHeader.ofData (requested := requested)
      headerPoint (PSum.inr roots) inputs matched actual.val
  change reads (ParameterRow.eliminate raw commonDegree budget lower fibre data.2 linear higherBranch)
  unfold ParameterRow.eliminate
  refine psum_property (First := ParameterRow.Matching raw) (Second := dataFor)
    raw.2.1 raw.2.2 data.2 _ _ reads ?_ ?_
  · intro reciprocal matched actual
    refine psigma_property (First := fun parameter => ParameterRow.Matching raw (PSum.inl parameter))
      (Second := fun parameter => dataFor (PSum.inl parameter))
      reciprocal matched actual linear reads ?_
    intro _one _inputs _matched _entries
    exact HEq.rfl
  · intro higherParameters matched actual
    refine psigma_property (First := fun parameter => ParameterRow.Matching raw (PSum.inr parameter))
      (Second := fun parameter => dataFor (PSum.inr parameter)) higherParameters matched actual
      (fun two rootInputs =>
        Sigma.casesOn (motive := fun rootInputs =>
          ParameterRow.Matching raw (PSum.inr ⟨two, rootInputs⟩) →
            dataFor (PSum.inr ⟨two, rootInputs⟩) → ComponentPoint.CacheHeader saved saved.payment source
              requested endpoint) rootInputs (higherBranch two))
      reads ?_
    intro two rootInputs matched actual
    refine sigma_property (First := fun inputs => ParameterRow.Matching raw (PSum.inr ⟨two, inputs⟩))
      (Second := fun inputs => dataFor (PSum.inr ⟨two, inputs⟩))
      rootInputs matched actual (higherBranch two) reads ?_
    intro _roots _inputs _matched actual
    exact heq_of_cast_read (Family := fun degree => Frame.Realization raw.1.val⁻¹ degree)
      (actual := actual.val.actual) (original := fibre.original) actual.property

end Fibres

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
