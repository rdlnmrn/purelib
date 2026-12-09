module

public import Purelib.Curves.Superelliptic.Infinity.Radial.Seeds
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Word
import Purelib.Data.Fin.Bijection.Path
import Purelib.Data.Vector.Dependent
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
import Purelib.Curves.Superelliptic.Infinity.VertexPayments
import Purelib.Curves.Superelliptic.Infinity.PaidVertices
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters.Homotopy
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Trace
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.Parameters
import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.Curves.Superelliptic.Basic
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Interpolation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# Retained radial perimeter

The eight stored fields retain the same reflection, budget, seed vector,
original physical witnesses and signed perimeter.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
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

section SourceRadialTransport

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

open SourceOccurrences (ReciprocalReflection)
open SourceOccurrences.ReciprocalChordSampling (HomotopyPayment)

namespace SourcePayments

namespace Radial

/-- The exact radial budget type over its retained reflection. -/
@[expose] public def BudgetAt (payments : SourcePayments saved initial requested)
    (reflection : ReciprocalReflection saved.occurrences) : Type _ :=
  ParameterBudget reflection.floor reflection.ceiling payments.bank.degree.val

/-- The original seed values and their retained q-frame equations. -/
@[expose] public def Seeds (payments : SourcePayments saved initial requested)
    (reflection : ReciprocalReflection saved.occurrences) (budget : BudgetAt payments reflection) : Type _ :=
  DependentVector fun index : Fin saved.sources.keys.length => RadialSeed payments reflection budget index

/-- The complete first fibres over their original signed source parameters. -/
@[expose] public def First (payments : SourcePayments saved initial requested)
    (reflection : ReciprocalReflection saved.occurrences) (budget : BudgetAt payments reflection) : Type _ :=
  DependentVector fun index : Fin saved.sources.keys.length =>
    HomotopyPayment.PointFibre budget
      (((saved.occurrences.get (ReciprocalReflection.sourceAt index)).point 0)⁻¹)

/-- The first fibre vector reads the same complete retained seed values. -/
@[expose] public def FirstRead (payments : SourcePayments saved initial requested)
    (reflection : ReciprocalReflection saved.occurrences) (budget : BudgetAt payments reflection)
    (seeds : Seeds payments reflection budget) (first : First payments reflection budget) : Prop :=
  ∀ index, first.get index = (seeds.get index).val

/-- The source coefficients read from the same original paid words. -/
@[expose] public def Scales : Type _ :=
  DependentVector fun index : Fin saved.sources.keys.length =>
    ComponentSampling.ParameterCoefficient (saved := saved) (source := ReciprocalReflection.sourceAt index)

/-- The retained depth at each original native source position. -/
@[expose] public def Depths : Type _ := DependentVector fun _ : Fin saved.sources.keys.length => Nat

/-- Every original physical sheet contributes to its retained source depth. -/
@[expose] public def DepthRead (payments : SourcePayments saved initial requested)
    (required : Depths (saved := saved)) : Prop :=
  ∀ index sheet, ComponentSampling.PaidVertices.depth saved.radius payments.branch
    (payments.paid (ReciprocalReflection.sourceAt index) sheet) ≤ required.get index

/-- The original raw source points with their signed-occurrence equations. -/
@[expose] public def Physical : Type _ :=
  DependentVector fun index : Fin saved.sources.keys.length =>
    {value : Canonical // value = (saved.occurrences.get (ReciprocalReflection.sourceAt index)).point 0}

/-- The complete moving-column perimeter over these same retained caches. -/
@[expose] public def PerimeterAt (payments : SourcePayments saved initial requested)
    (reflection : ReciprocalReflection saved.occurrences) (budget : BudgetAt payments reflection)
    (scales : Scales (saved := saved)) (required : Depths (saved := saved))
    (physical : Physical (saved := saved)) (first : First payments reflection budget) : Type _ :=
  ReciprocalReflection.Perimeter reflection budget scales required physical first initial

end Radial

set_option genInjectivity false in
/-- The radial caches derived from the same complete original source-payment bank.

The exact record retains all eight original data values. The
first-vector and paid-depth proofs are paired with their same retained
values, and the perimeter keeps precisely those fields as indices. It
introduces no further cache or copy of the original payments.
-/
public structure Radial (payments : SourcePayments saved initial requested) where
  /-- The same one-time reflection of the original signed source word. -/
  reflection : ReciprocalReflection saved.occurrences
  /-- The original distinct radial budget over that same retained reflection. -/
  budget : Radial.BudgetAt payments reflection
  /-- The complete original q-frame seeds retained without preparing or retagging them again. -/
  seeds : Radial.Seeds payments reflection budget
  /-- The complete first-fibre vector paired with its seed-readback proof. -/
  firstSaved : {value : Radial.First payments reflection budget //
    Radial.FirstRead payments reflection budget seeds value}
  /-- The retained coefficients of the original source-payment words. -/
  scales : Radial.Scales (saved := saved)
  /-- The maximum depth vector for the original native sources paired with its sheet-depth bound. -/
  requiredSaved : {value : Radial.Depths (saved := saved) // Radial.DepthRead payments value}
  /-- The original raw physical-source points with their same signed-occurrence equations. -/
  physical : Radial.Physical (saved := saved)
  /-- The complete perimeter prepared from the same retained reflection, budget and endpoint values. -/
  perimeterSaved : Radial.PerimeterAt payments reflection budget scales requiredSaved.val physical firstSaved.val

namespace Radial

section RetainedFields

variable {payments : SourcePayments saved initial requested}

/-- Read the same complete first-fibre vector passed to the moving-column producer. -/
public def first (radial : Radial payments) : First payments radial.reflection radial.budget := radial.firstSaved.val

/-- The first-fibre vector consists of the same complete retained seed values. -/
public theorem first_read (radial : Radial payments) :
    FirstRead payments radial.reflection radial.budget radial.seeds radial.first := radial.firstSaved.property

/-- Read the same actual maximum depth vector for the original native sources. -/
public def required (radial : Radial payments) : Depths (saved := saved) := radial.requiredSaved.val

/-- Every original physical-sheet depth is bounded by that same retained vector. -/
public theorem required_read (radial : Radial payments) :
    DepthRead payments radial.required := radial.requiredSaved.property

/-- Read the complete perimeter prepared from the same retained reflection, budget and endpoint values. -/
public def perimeter (radial : Radial payments) :
    PerimeterAt payments radial.reflection radial.budget radial.scales radial.required radial.physical radial.first :=
  radial.perimeterSaved

end RetainedFields

/-- Assemble the radial cache from its actual completed values and original readbacks. -/
public def ofValues (payments : SourcePayments saved initial requested)
    (reflection : ReciprocalReflection saved.occurrences) (budget : BudgetAt payments reflection)
    (seeds : Seeds payments reflection budget) (first : First payments reflection budget)
    (firstRead : FirstRead payments reflection budget seeds first)
    (scales : Scales (saved := saved)) (required : Depths (saved := saved))
    (requiredRead : DepthRead payments required) (physical : Physical (saved := saved))
    (perimeter : PerimeterAt payments reflection budget scales required physical first) : Radial payments :=
  ⟨reflection, budget, seeds, ⟨first, firstRead⟩, scales, ⟨required, requiredRead⟩, physical, perimeter⟩

end Radial

namespace Radial

variable {payments : SourcePayments saved initial requested}

/-- The retained whole all-source radial fold equates its original-q-source and reflected-perimeter actions. -/
public theorem matching (radial : Radial payments) (label : Fin payments.bank.degree.val.value) :
    (Fin.Bijection.along id (List.ofFn radial.perimeter.sourceMatching)).forward label =
      (Fin.Bijection.along id (List.ofFn radial.perimeter.targetMatching)).forward label :=
  radial.perimeter.matching label

end Radial

end SourcePayments

end SourceRadialTransport

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
