module

public import Purelib.Curves.Superelliptic.Infinity.Sampling.VertexPayments
public import Purelib.Curves.Superelliptic.Infinity.Sampling.HomotopyRows
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeTransport
public import Purelib.Data.Gaussian.Power.Bounds
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibreWord
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterTransport
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativePayment
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Order
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace

/-!
# Paid vertices of the retained boundary word

The selected depth, original point entries, reciprocal parameters and
native transport remain in one dependent word value. Its readbacks use
the recorded fields and the same dyadic refinement.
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
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Approximation.Rational.Geometric
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources

namespace ComponentSampling

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat}

/-- The actual reciprocal parameter program and its original saved-source equation. -/
@[expose] public def ParameterProgram :=
  {value : Rational → Canonical // ∀ time, value time = ((saved.occurrences.get source).point time)⁻¹}

/-- The supplied source's exact reciprocal variation coefficient. -/
@[expose] public def ParameterCoefficient :=
  {value : Rational // value =
    inverseSlope saved.framed.bank.ambient.normSqBound (saved.framed.bank.radius ^ 2) 1 *
      normSq ((saved.occurrences.get source).key.2 - (saved.occurrences.get source).key.1)}

namespace PaidVertices

/-- The same retained q transport, component payments, native steps and homotopy rows.

This exact type view names the original final dependent tail over its
supplied endpoint, sampling and word caches. All four values keep their
original order and indices; no owner, proof, callback or preparation is
added to the tuple.
-/
@[expose] public def TransportTail
    (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
    (initial requested : Nat) (degree : Nat.Positive.RootDegree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (endpoints : {actual : Endpoints (requested := requested) radius //
      actual.1.roots.degree.val = degree})
    (chordSampling : SourceOccurrences.ReciprocalChordSampling saved.occurrences source
      (saved.framed.bank.radius ^ 2) saved.framed.bank.ambient.normSqBound initial)
    (homotopy : SourceOccurrences.ReciprocalChordSampling.HomotopyPayment chordSampling degree)
    (parameter : ParameterProgram (saved := saved) (source := source))
    (native : ComponentPoint.NativePayment endpoints.val.1 degree budget)
    (floor : Nat)
    (sampling : BranchSampling (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch floor)
    (targets : PaidWord radius branch floor sampling)
    (entries : VertexEntries radius branch floor sampling targets endpoints.val) : Type _ :=
  (transport : ComponentPoint.ParameterTransport endpoints.val.1 endpoints.val.2 degree endpoints.property
    budget parameter.val parameter.property targets.val entries.val (min budget.bound native.allowance)) ×
  (_payments : VertexPayments radius branch floor sampling targets endpoints.val entries) ×
  (_nativeSteps : ComponentPoint.NativeTransport endpoints.val.1 degree endpoints.property endpoints.val.2 budget
    parameter.val parameter.property targets.val entries.val (min budget.bound native.allowance) transport) ×
    HomotopyRows chordSampling homotopy transport

/-- The retained reciprocal chord sampling, homotopy payment, parameter program and variation bound.

All four fields depend only on the saved source occurrence, initial depth
and common positive root degree. Each projection reads that identical
retained value without recomputing any chord or variation bound.
-/
@[expose] public def ReciprocalData (initial : Nat) (degree : Nat.Positive.RootDegree) : Type _ :=
  (chords : SourceOccurrences.ReciprocalChordSampling saved.occurrences source
    (saved.framed.bank.radius ^ 2) saved.framed.bank.ambient.normSqBound initial) ×
  SourceOccurrences.ReciprocalChordSampling.HomotopyPayment chords degree ×
  (ParameterProgram (saved := saved) (source := source) ×
    ParameterCoefficient (saved := saved) (source := source))

namespace ReciprocalData

variable {initial : Nat} {degree : Nat.Positive.RootDegree}

/-- Read the reciprocal chord sampling prepared on the retained source occurrence. -/
@[expose] public def chords
    (data : ReciprocalData (saved := saved) (source := source) initial degree) :
    SourceOccurrences.ReciprocalChordSampling saved.occurrences source
      (saved.framed.bank.radius ^ 2) saved.framed.bank.ambient.normSqBound initial :=
  data.1

/-- Read the reciprocal homotopy payment at the common positive degree. -/
@[expose] public def homotopyPayment
    (data : ReciprocalData (saved := saved) (source := source) initial degree) :
    SourceOccurrences.ReciprocalChordSampling.HomotopyPayment data.chords degree :=
  data.2.1

/-- Read the exact reciprocal parameter program along the retained source occurrence. -/
@[expose] public def parameter
    (data : ReciprocalData (saved := saved) (source := source) initial degree) :
    ParameterProgram (saved := saved) (source := source) :=
  data.2.2.1

/-- Read the reciprocal variation coefficient for the retained source occurrence. -/
@[expose] public def variation
    (data : ReciprocalData (saved := saved) (source := source) initial degree) :
    ParameterCoefficient (saved := saved) (source := source) :=
  data.2.2.2

end ReciprocalData

/-- The retained branch sampling, paid dyadic target word and dependent vertex entries. -/
@[expose] public def SamplingTail
    (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
    (requested : Nat)
    (endpoints : Endpoints (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (requested := requested) radius) (floor : Nat) : Type _ :=
  (sampling : BranchSampling (saved := saved) (source := source) (coordinates := coordinates)
    (sheet := sheet) radius branch floor) ×
  (word : PaidWord radius branch floor sampling) ×
  VertexEntries radius branch floor sampling word endpoints

/-- The retained native payment, q-depth selection, common floor and sampling tail. -/
@[expose] public def SpineData
    (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
    (initial requested : Nat) (degree : Nat.Positive.RootDegree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (endpoints : {actual : Endpoints (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (requested := requested) radius // actual.1.roots.degree.val = degree})
    (reciprocal : ReciprocalData (saved := saved) (source := source) initial degree) : Type _ :=
  (native : ComponentPoint.NativePayment endpoints.val.1 degree budget) ×
  (qDepth : Search.Selection (reciprocal.variation.val * ((0 : Rational) - 1) ^ 2) initial
    (min budget.bound native.allowance)) ×
  ((floor : {value : Nat // value =
      Nat.max qDepth.stage (reciprocal.homotopyPayment.clocks.stage + reciprocal.homotopyPayment.clocks.stage)}) ×
    SamplingTail radius branch requested endpoints.val floor.val)

/-- The retained source fibre, target fibres along the paid word and transport tail. -/
@[expose] public def FibreTail
    (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
    (initial requested : Nat) (degree : Nat.Positive.RootDegree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (endpoints : {actual : Endpoints (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (requested := requested) radius // actual.1.roots.degree.val = degree})
    (reciprocal : ReciprocalData (saved := saved) (source := source) initial degree)
    (spine : SpineData radius branch initial requested degree budget endpoints reciprocal) : Type _ :=
  (sourceFibre : {value : ParameterBudget.Fibre budget reciprocal.parameter.val
      (ComponentPoint.parameter_lower reciprocal.parameter.val reciprocal.parameter.property)
      ⟨0, by constructor <;> decide⟩ //
    value.original = endpoints.val.1.frameAt degree endpoints.property (reciprocal.parameter.val 0)
      (reciprocal.parameter.property 0)}) ×
  ({values : ParameterBudget.Trace.TargetFibres budget reciprocal.parameter.val
      (ComponentPoint.parameter_lower reciprocal.parameter.val reciprocal.parameter.property) spine.2.2.2.2.1.val //
    ComponentPoint.QFibresOriginal endpoints.val.1 degree endpoints.property budget
      reciprocal.parameter.val reciprocal.parameter.property
      (ComponentPoint.parameter_lower reciprocal.parameter.val reciprocal.parameter.property)
      ⟨0, by constructor <;> decide⟩ endpoints.val.1 sourceFibre.val spine.2.2.2.2.1.val
      spine.2.2.2.2.2.val values}) ×
  TransportTail radius branch initial requested degree budget
    endpoints reciprocal.chords reciprocal.homotopyPayment reciprocal.parameter
    spine.1 spine.2.2.1.val spine.2.2.2.1 spine.2.2.2.2.1 spine.2.2.2.2.2

end PaidVertices

/-- The common positive-degree word, point caches, q transport and genuine branch evidence.

One retained reciprocal homotopy payment and the original q budget
choose the maximum of the q stage and the combined base-edge and row
stages before component selection. Both refinement stages equal the
retained homotopy clock stage. Both branches retain their original endpoint
frames and one point spine; the q-fibre vector and component payments consume that same
spine. The original branch payments then derive the component premises
for the same trace's native-step consumer, which retains the original
physical sheet and supplied right endpoint.
-/
@[expose] public def PaidVertices
    (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
    (initial requested : Nat)
    (degree : Nat.Positive.RootDegree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree) : Type _ :=
  (endpoints : {actual : Endpoints (saved := saved) (source := source) (coordinates := coordinates)
    (sheet := sheet) (requested := requested) radius // actual.1.roots.degree.val = degree}) ×
  (reciprocal : PaidVertices.ReciprocalData (saved := saved) (source := source) initial degree) ×
  ((spine : PaidVertices.SpineData radius branch initial requested degree budget endpoints reciprocal) ×
    PaidVertices.FibreTail radius branch initial requested degree budget endpoints reciprocal spine)

namespace PaidVertices

variable {radius : ParameterRadius retained movementStart} {branch : BranchPayments retained radius}
  {degree : Nat.Positive.RootDegree}
  {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
    (saved.framed.bank.radius ^ 2)⁻¹ degree}

/-- Read the retained endpoint component points certified to have the common positive degree. -/
@[expose] public def endpoints
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    {actual : Endpoints (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (requested := requested) radius // actual.1.roots.degree.val = degree} :=
  vertices.1

/-- Read the reciprocal chord sampling prepared on the retained source occurrence. -/
@[expose] public def chords
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    SourceOccurrences.ReciprocalChordSampling saved.occurrences source
      (saved.framed.bank.radius ^ 2) saved.framed.bank.ambient.normSqBound initial :=
  vertices.2.1.chords

/-- Read the reciprocal homotopy payment at the common positive degree. -/
@[expose] public def homotopyPayment
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    SourceOccurrences.ReciprocalChordSampling.HomotopyPayment vertices.chords degree :=
  vertices.2.1.homotopyPayment

/-- Read the exact reciprocal parameter program along the retained source occurrence. -/
@[expose] public def parameter
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    ParameterProgram (saved := saved) (source := source) :=
  vertices.2.1.parameter

/-- Read the reciprocal variation coefficient for the retained source occurrence. -/
@[expose] public def variation
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    ParameterCoefficient (saved := saved) (source := source) :=
  vertices.2.1.variation

/-- Read the native payment and displacement allowance anchored at the first endpoint. -/
@[expose] public def native
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    ComponentPoint.NativePayment vertices.endpoints.val.1 degree budget :=
  vertices.2.2.1.1

/-- Read the q-depth search selection meeting both the budget bound and native allowance. -/
@[expose] public def qDepth
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    Search.Selection (vertices.variation.val * ((0 : Rational) - 1) ^ 2) initial
      (min budget.bound vertices.native.allowance) :=
  vertices.2.2.1.2.1

/-- Read the common depth floor dominating both the q stage and doubled homotopy clock stage. -/
@[expose] public def floor
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    {value : Nat // value =
      Nat.max vertices.qDepth.stage
        (vertices.homotopyPayment.clocks.stage + vertices.homotopyPayment.clocks.stage)} :=
  vertices.2.2.1.2.2.1

/-- Read the branch sampling prepared at the retained common depth floor. -/
@[expose] public def sampling
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    BranchSampling (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch vertices.floor.val :=
  vertices.2.2.1.2.2.2.1

/-- Read the paid dyadic target word determined by the retained branch sampling. -/
@[expose] public def word
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    PaidWord radius branch vertices.floor.val vertices.sampling :=
  vertices.2.2.1.2.2.2.2.1

/-- Read the dependent vertex-point entries along the paid target word. -/
@[expose] public def entries
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    VertexEntries radius branch vertices.floor.val vertices.sampling vertices.word vertices.endpoints.val :=
  vertices.2.2.1.2.2.2.2.2

/-- Read the source parameter fibre at clock zero certified to match the first endpoint frame. -/
@[expose] public def sourceFibre
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    {value : ParameterBudget.Fibre budget vertices.parameter.val
        (ComponentPoint.parameter_lower vertices.parameter.val vertices.parameter.property)
        ⟨0, by constructor <;> decide⟩ //
      value.original = vertices.endpoints.val.1.frameAt degree vertices.endpoints.property
        (vertices.parameter.val 0) (vertices.parameter.property 0)} :=
  vertices.2.2.2.1

/-- Read the target parameter fibres along the paid word matching the retained vertex entries. -/
@[expose] public def fibres
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    {values : ParameterBudget.Trace.TargetFibres budget vertices.parameter.val
        (ComponentPoint.parameter_lower vertices.parameter.val vertices.parameter.property) vertices.word.val //
      ComponentPoint.QFibresOriginal vertices.endpoints.val.1 degree vertices.endpoints.property budget
        vertices.parameter.val vertices.parameter.property
        (ComponentPoint.parameter_lower vertices.parameter.val vertices.parameter.property)
        ⟨0, by constructor <;> decide⟩ vertices.endpoints.val.1 vertices.sourceFibre.val vertices.word.val
        vertices.entries.val values} :=
  vertices.2.2.2.2.1

/-- Read the retained q transport, vertex payments, native transport and homotopy rows. -/
@[expose] public def transportTail
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    TransportTail radius branch initial requested degree budget
      vertices.endpoints vertices.chords vertices.homotopyPayment vertices.parameter
      vertices.native vertices.floor.val vertices.sampling vertices.word vertices.entries :=
  vertices.2.2.2.2.2

end PaidVertices

end ComponentSampling

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
