module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterTransport
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.TracePayment
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibreWord
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Parameters
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.List.DependentProduct
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Moves
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport

/-!
# Preparing retained q parameter transport

The supplied point word and prepared fibres determine one retained move
vector and fine trace. The packed endpoint transport consumes that same
trace with its original source and terminal realizations.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power (Frame)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace ComponentPoint

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

/-- Construct q-transport from the same saved word, Point spine and retained prepared fibres.

The actual source fibre and target vector are values from the original
paired producer under this same q budget. Its constructor-derived frame
identities retain both original endpoint Points. The unchanged q request
pays one positive move vector, then original Trace.ofMoves and
Transport.ofTrace pack those same nodes and moves. The maker appears
only in erased terminal-ownership proofs; no fibre is prepared again.
-/
public def prepareTransport
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (rightPoint : ComponentPoint saved payment source coordinates sheet requested
      ⟨1, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree) (degree_eq : anchor.roots.degree.val = degree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹)
    (coefficient : Rational)
    (coefficient_eq : coefficient =
      inverseSlope saved.framed.bank.ambient.normSqBound (saved.framed.bank.radius ^ 2) 1 *
        normSq ((saved.occurrences.get source).key.2 - (saved.occurrences.get source).key.1))
    (initial : Nat) (allowance : Rational)
    (request : Search.Selection (coefficient * ((0 : Rational) - 1) ^ 2) initial allowance)
    (allowanceSmall : allowance ≤ budget.bound) (depth : Nat) (depthLater : request.stage ≤ depth)
    (targets : {word : List Subdivision.Endpoint // word = Subdivision.dyadicTargets depth
      ⟨0, by constructor <;> decide⟩ ⟨1, by constructor <;> decide⟩})
    (make : ∀ endpoint, ComponentPoint saved payment source coordinates sheet requested endpoint)
    (points : List.DependentProduct targets.val (fun index =>
      ComponentPoint saved payment source coordinates sheet requested (targets.val.get index)))
    (points_eq : points = entriesOfFn targets.val make)
    (make_one : make ⟨1, by constructor <;> decide⟩ = rightPoint)
    (sourceFibre : ParameterBudget.Fibre budget parameterAt (parameter_lower parameterAt parameter_eq)
      ⟨0, by constructor <;> decide⟩)
    (fibres : ParameterBudget.Trace.TargetFibres budget parameterAt (parameter_lower parameterAt parameter_eq)
      targets.val)
    (originals : QFibresOriginal anchor degree degree_eq budget parameterAt parameter_eq
      (parameter_lower parameterAt parameter_eq) ⟨0, by constructor <;> decide⟩ anchor sourceFibre
      targets.val points fibres) :
    ParameterTransport anchor rightPoint degree degree_eq budget parameterAt parameter_eq
      targets.val points allowance := by
  let left : Subdivision.Endpoint := ⟨0, by constructor <;> decide⟩
  let right : Subdivision.Endpoint := ⟨1, by constructor <;> decide⟩
  let parameterLower := parameter_lower parameterAt parameter_eq
  have nonnegative : 0 ≤ coefficient := by
    have original := Arithmetic.mul_nonneg_direct
      (inverseSlope_nonnegative saved.framed.bank.ambient.normSqBound_nonneg
        (Arithmetic.pow_pos_direct saved.framed.bank.radius_positive 2) 1)
      (normSq_nonneg ((saved.occurrences.get source).key.2 - (saved.occurrences.get source).key.1))
    exact Eq.mpr (congrArg (fun value : Rational => 0 ≤ value) coefficient_eq) original
  have variation : ∀ first last, (0 ≤ first ∧ first ≤ 1) → (0 ≤ last ∧ last ≤ 1) →
      normSq (parameterAt first - parameterAt last) ≤ coefficient * (first - last) ^ 2 := by
    intro first last firstInside lastInside
    have readings := congrArg₂ (fun first last : Canonical => normSq (first - last))
      (parameter_eq first) (parameter_eq last)
    exact readings.trans_le
      ((saved.occurrences.reciprocal_variation source firstInside lastInside).trans_eq
        (congrArg (fun value : Rational => value * (first - last) ^ 2) coefficient_eq.symm))
  let first := sourceFibre.original
  let last := rightPoint.frameAt degree ((rightPoint.roots.degree_eq anchor.roots).trans degree_eq)
    (parameterAt 1) (parameter_eq 1)
  let ceiling := quarterRadius (coefficient * (left.parameter - right.parameter) ^ 2) depth
  have ceilingSmall : ceiling < budget.bound :=
    (request.later_accurate depthLater).trans_le allowanceSmall
  have originalBounded := ParameterBudget.TargetsBounded.dyadic parameterAt coefficient nonnegative variation
    depth left right (by decide : (0 : Rational) ≤ 1)
  have bounded : ParameterBudget.TargetsBounded parameterAt ceiling left targets.val :=
    Eq.mpr (congrArg (fun word : List Subdivision.Endpoint =>
      ParameterBudget.TargetsBounded parameterAt ceiling left word) targets.property) originalBounded
  let nodes : ParameterBudget.Trace.TargetFibres budget parameterAt parameterLower
      (left :: targets.val) := .cons sourceFibre fibres
  let moves := ParameterBudget.Trace.TargetFibres.prepareMoves budget parameterAt parameterLower
    ceiling ceilingSmall left targets.val nodes bounded
  have ordered (index : Fin targets.val.length) :
      ((left :: targets.val)[index.castSucc.val]'index.castSucc.isLt).parameter ≤
        ((left :: targets.val)[index.succ.val]'index.succ.isLt).parameter :=
    (ParameterBudget.TargetsBounded.consecutive parameterAt ceiling left targets.val bounded index).1
  have small (index : Fin targets.val.length) : ParameterBudget.ImageSmall budget parameterAt
      ((left :: targets.val)[index.castSucc.val]'index.castSucc.isLt)
      ((left :: targets.val)[index.succ.val]'index.succ.isLt) := by
    intro time before after
    exact ((ParameterBudget.TargetsBounded.consecutive parameterAt ceiling left targets.val bounded index).2
      time before after).trans_lt ceilingSmall
  let trace := ParameterBudget.Trace.ofMoves budget parameterAt parameterLower left targets.val nodes moves ordered
    small
  have originalEndpoint := ParameterBudget.Trace.ofMoves_endpoint budget parameterAt parameterLower
    left targets.val nodes moves ordered small
  have finalEndpoint : Subdivision.finalTarget left targets.val = right :=
    (congrArg (Subdivision.finalTarget left) targets.property).trans
      (Subdivision.dyadicTargets_finalTarget depth left right)
  have endpoint : trace.endpoint = right := originalEndpoint.trans finalEndpoint
  have nonempty : targets.val ≠ [] := by
    intro empty
    have length := (congrArg List.length targets.property).trans (Subdivision.dyadicTargets_length depth left right)
    rewrite [empty] at length
    exact (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))).symm length
  have originalTerminal := ParameterBudget.Trace.ofMoves_terminal budget parameterAt parameterLower
    left targets.val nodes moves ordered small
  let final := Subdivision.finalTarget left targets.val
  let frames := fun endpoint : Subdivision.Endpoint =>
    let entry := make endpoint
    entry.frameAt degree ((entry.roots.degree_eq anchor.roots).trans degree_eq)
      (parameterAt endpoint.parameter) (parameter_eq endpoint.parameter)
  have originalRead := congrArg
    (fun fibre : ParameterBudget.Fibre budget parameterAt parameterLower final => fibre.original) originalTerminal
  have builtOriginals : QFibresOriginal anchor degree degree_eq budget parameterAt parameter_eq parameterLower
      left anchor sourceFibre targets.val (entriesOfFn targets.val make) fibres :=
    Eq.mp (congrArg (fun stored => QFibresOriginal anchor degree degree_eq budget parameterAt parameter_eq
      parameterLower left anchor sourceFibre targets.val stored fibres) points_eq) originals
  have builtRead := qFibres_final_original anchor degree degree_eq budget parameterAt parameter_eq
    parameterLower left anchor sourceFibre targets.val make fibres builtOriginals nonempty
  have frameRead : (trace.fibreAt final originalEndpoint).original = frames final :=
    originalRead.trans builtRead
  have frameTransport (middle right : Subdivision.Endpoint) (same : middle = right) :
      Eq.mp (congrArg (fun endpoint : Subdivision.Endpoint =>
        Frame.Realization (parameterAt endpoint.parameter) degree) same) (frames middle) = frames right := by
    cases same
    rfl
  have rightRead : frames right = last :=
    congrArg (fun entry : ComponentPoint saved payment source coordinates sheet requested right =>
      entry.frameAt degree ((entry.roots.degree_eq anchor.roots).trans degree_eq)
        (parameterAt 1) (parameter_eq 1)) make_one
  have terminalOriginal : (trace.fibreAt right endpoint).original = last := by
    let owns : ((parameter : Canonical) × PSigma fun paid :
        saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq parameter =>
        ParameterBudget.FibreAt budget parameter paid) → Prop := fun actual =>
      ∃ pointRead : actual.1 = parameterAt right.parameter,
        Eq.mp (congrArg (fun parameter : Canonical => Frame.Realization parameter degree) pointRead)
          (ParameterBudget.FibreAt.original actual.2.2) = last
    have finalOwned : owns ⟨parameterAt final.parameter, parameterLower final.parameter final.inside,
        trace.fibreAt final originalEndpoint⟩ := by
      refine ⟨congrArg (fun point : Subdivision.Endpoint => parameterAt point.parameter) finalEndpoint, ?_⟩
      exact (congrArg (fun original : Frame.Realization (parameterAt final.parameter) degree =>
        Eq.mp (congrArg (fun point : Subdivision.Endpoint =>
          Frame.Realization (parameterAt point.parameter) degree) finalEndpoint) original) frameRead).trans
            ((frameTransport final right finalEndpoint).trans rightRead)
    have finalData := ParameterBudget.Trace.fibreAt_data budget parameterAt parameterLower trace final originalEndpoint
    have rightData := ParameterBudget.Trace.fibreAt_data budget parameterAt parameterLower trace right endpoint
    have rightOwned : owns ⟨parameterAt right.parameter, parameterLower right.parameter right.inside,
        trace.fibreAt right endpoint⟩ :=
      Eq.mpr (congrArg owns (rightData.trans finalData.symm)) finalOwned
    rcases rightOwned with ⟨_pointRead, same⟩
    exact same
  have pointOriginal := qFibres_source_original anchor degree degree_eq budget parameterAt parameter_eq
    parameterLower left anchor sourceFibre targets.val points fibres originals
  have sourceOriginal : sourceFibre.original = first := rfl
  let transport := ParameterBudget.Transport.ofTrace budget parameterAt parameterLower left right first last
    sourceFibre sourceOriginal trace endpoint terminalOriginal
  have wordRead := ParameterBudget.Transport.ofTrace_targets budget parameterAt parameterLower left right
    first last sourceFibre sourceOriginal trace endpoint terminalOriginal
  have storedWord : transport.trace.targets = targets.val := wordRead.trans
    (ParameterBudget.Trace.ofMoves_targets budget parameterAt parameterLower left targets.val nodes moves ordered small)
  have traceWord := ParameterBudget.Trace.ofMoves_targets budget parameterAt parameterLower
    left targets.val nodes moves ordered small
  have tracePaid := qFibres_payment anchor degree degree_eq budget parameterAt parameter_eq
    parameterLower ceiling allowance (request.later_accurate depthLater).le left anchor sourceFibre
    targets.val points fibres originals moves ordered small bounded
  have matchingRead (index : Fin degree.value) :
      transport.trace.matching.forward index = trace.matching.forward index :=
    ParameterBudget.Transport.ofTrace_trace_matching budget parameterAt parameterLower left right first last
      sourceFibre sourceOriginal trace endpoint terminalOriginal index
  exact ⟨parameterLower, ⟨⟨first, pointOriginal⟩, fibres, ⟨last, rfl⟩, ⟨sourceFibre, sourceOriginal⟩,
    ⟨trace, traceWord, fun _word => tracePaid⟩, ⟨transport, storedWord, matchingRead⟩⟩⟩

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
