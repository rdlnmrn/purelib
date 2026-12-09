module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibreWord
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace.Moves
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace

/-!
# Original point payments on retained q traces

The original point word supplies the same source and final frame readbacks.
The trace records the original frame and paid edge allowance at each node,
using the stored fibres and consecutive moves.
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

/-- Read the retained source frame from the same point-and-fibre ownership view. -/
public theorem qFibres_source_original
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree) (degree_eq : anchor.roots.degree.val = degree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time))
    (current : Subdivision.Endpoint)
    (entry : ComponentPoint saved payment source coordinates sheet requested current)
    (fibre : ParameterBudget.Fibre budget parameterAt parameterLower current)
    (targets : List Subdivision.Endpoint)
    (entries : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets)
    (fibres : ParameterBudget.Trace.TargetFibres budget parameterAt parameterLower targets)
    (originals : QFibresOriginal anchor degree degree_eq budget parameterAt parameter_eq parameterLower
      current entry fibre targets entries fibres) :
    fibre.original = entry.frameAt degree ((entry.roots.degree_eq anchor.roots).trans degree_eq)
      (parameterAt current.parameter) (parameter_eq current.parameter) := by
  cases targets with
  | nil =>
    cases fibres
    exact originals
  | cons next remaining =>
    cases fibres with
    | cons nextFibre fibres => exact originals.1

/-- Read the actual final Point's original frame from the same retained q-fibre vector.

The original list, point product and dependent-vector tails are traversed
in lockstep. The maker appears only in this ownership proof; no Point,
root, name, frame or prepared fibre is evaluated a second time.
-/
public theorem qFibres_final_original
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree) (degree_eq : anchor.roots.degree.val = degree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time))
    : (current : Subdivision.Endpoint) →
    (entry : ComponentPoint saved payment source coordinates sheet requested current) →
    (fibre : ParameterBudget.Fibre budget parameterAt parameterLower current) →
    (targets : List Subdivision.Endpoint) →
    (make : ∀ endpoint, ComponentPoint saved payment source coordinates sheet requested endpoint) →
    (fibres : ParameterBudget.Trace.TargetFibres budget parameterAt parameterLower targets) →
    QFibresOriginal anchor degree degree_eq budget parameterAt parameter_eq parameterLower current entry fibre
      targets (entriesOfFn targets make) fibres → targets ≠ [] →
    (ParameterBudget.Trace.TargetFibres.final budget parameterAt parameterLower current fibre targets fibres).original =
      (make (Subdivision.finalTarget current targets)).frameAt degree
        (((make (Subdivision.finalTarget current targets)).roots.degree_eq anchor.roots).trans degree_eq)
        (parameterAt (Subdivision.finalTarget current targets).parameter)
        (parameter_eq (Subdivision.finalTarget current targets).parameter)
  | _current, _entry, _fibre, [], _make, .nil, _originals, nonempty => False.elim (nonempty rfl)
  | _current, _entry, _fibre, [_next], _make, .cons _nextFibre .nil, originals, _nonempty => originals.2
  | _current, _entry, _fibre, next :: after :: remaining, make, .cons nextFibre fibres, originals, _nonempty =>
      qFibres_final_original anchor degree degree_eq budget parameterAt parameter_eq parameterLower
        next (make next) nextFibre (after :: remaining) make fibres originals.2 (by intro empty; cases empty)

/-- Transport the stored point spine only along equality of its original target word. -/
@[expose] public def castWord {first last : List Subdivision.Endpoint} (same : first = last)
    (entries : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) first) :
    WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) last := same ▸ entries

/-- Word transport preserves the actual head and transports the same stored tail. -/
private theorem castWord_cons {first last : List Subdivision.Endpoint} (same : first = last)
    {next : Subdivision.Endpoint}
    (entry : ComponentPoint saved payment source coordinates sheet requested next)
    (entries : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) first) :
    castWord (congrArg (List.cons next) same) (entry, entries) = (entry, castWord same entries) := by
  cases same
  rfl

/-- The actual trace rows retain their original point frames and paid spatial allowance.

This exact proposition follows the existing trace constructors and original
point-product spine. It records no new frame or move, and its edge bound is
derived from the same saved dyadic request when the trace is constructed.
-/
@[expose] public def TracePayment
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree) (degree_eq : anchor.roots.degree.val = degree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time))
    (allowance : Rational) :
    (current : Subdivision.Endpoint) →
    (entry : ComponentPoint saved payment source coordinates sheet requested current) →
    (fibre : ParameterBudget.Fibre budget parameterAt parameterLower current) →
    (trace : ParameterBudget.Trace budget parameterAt parameterLower current fibre) →
    WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) trace.targets → Prop
  | current, entry, fibre, .nil _ _, _entries =>
      fibre.original = entry.frameAt degree ((entry.roots.degree_eq anchor.roots).trans degree_eq)
        (parameterAt current.parameter) (parameter_eq current.parameter)
  | current, entry, fibre, .cons next nextFibre _ordered _small _move remaining, entries =>
      fibre.original = entry.frameAt degree ((entry.roots.degree_eq anchor.roots).trans degree_eq)
        (parameterAt current.parameter) (parameter_eq current.parameter) ∧
      normSq (parameterAt current.parameter - parameterAt next.parameter) ≤ allowance ∧
      TracePayment anchor degree degree_eq budget parameterAt parameter_eq parameterLower allowance
        next entries.1 nextFibre remaining entries.2

/-- Read the original point frame retained at the actual current trace node. -/
public theorem tracePayment_original
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree) (degree_eq : anchor.roots.degree.val = degree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time))
    (allowance : Rational) (current : Subdivision.Endpoint)
    (entry : ComponentPoint saved payment source coordinates sheet requested current)
    (fibre : ParameterBudget.Fibre budget parameterAt parameterLower current)
    (trace : ParameterBudget.Trace budget parameterAt parameterLower current fibre)
    (entries : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) trace.targets)
    (paid : TracePayment anchor degree degree_eq budget parameterAt parameter_eq parameterLower allowance
      current entry fibre trace entries) :
    fibre.original = entry.frameAt degree ((entry.roots.degree_eq anchor.roots).trans degree_eq)
      (parameterAt current.parameter) (parameter_eq current.parameter) := by
  cases trace with
  | nil => exact paid
  | cons => exact paid.1

/-- Actual retained nodes and moves inherit their Point frames and paid edge allowance.

Only original Trace.ofMoves equations and the same whole-image bounds
are used. Complete existing fibres and their original-frame ownership
are consumed without repeating any move or preparation.
-/
public theorem qFibres_payment
    (anchor : ComponentPoint saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree) (degree_eq : anchor.roots.degree.val = degree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹)
    (parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time))
    (ceiling allowance : Rational) (paid : ceiling ≤ allowance) :
    (current : Subdivision.Endpoint) →
    (entry : ComponentPoint saved payment source coordinates sheet requested current) →
    (fibre : ParameterBudget.Fibre budget parameterAt parameterLower current) →
    (targets : List Subdivision.Endpoint) →
    (entries : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets) →
    (fibres : ParameterBudget.Trace.TargetFibres budget parameterAt parameterLower targets) →
    QFibresOriginal anchor degree degree_eq budget parameterAt parameter_eq parameterLower
      current entry fibre targets entries fibres →
    (moves :
      let nodes : ParameterBudget.Trace.TargetFibres budget parameterAt parameterLower
          (current :: targets) := .cons fibre fibres
      DependentVector fun index : Fin targets.length =>
        Frame.Move (ParameterBudget.Fibre.frame (nodes.get index.castSucc))
          (ParameterBudget.Fibre.frame (nodes.get index.succ))) →
    (ordered : ∀ index : Fin targets.length,
      ((current :: targets)[index.castSucc.val]'index.castSucc.isLt).parameter ≤
        ((current :: targets)[index.succ.val]'index.succ.isLt).parameter) →
    (small : ∀ index : Fin targets.length, ParameterBudget.ImageSmall budget parameterAt
      ((current :: targets)[index.castSucc.val]'index.castSucc.isLt)
      ((current :: targets)[index.succ.val]'index.succ.isLt)) →
    (bounded : ParameterBudget.TargetsBounded parameterAt ceiling current targets) →
    TracePayment anchor degree degree_eq budget parameterAt parameter_eq parameterLower allowance
      current entry fibre
      (ParameterBudget.Trace.ofMoves budget parameterAt parameterLower current targets
        (.cons fibre fibres) moves ordered small)
      (castWord (ParameterBudget.Trace.ofMoves_targets budget parameterAt parameterLower
        current targets (.cons fibre fibres) moves ordered small).symm entries)
  | _current, _entry, _fibre, [], _entries, .nil, originals, .nil, _ordered, _small, _bounded => originals
  | current, entry, fibre, next :: remaining, entries, .cons nextFibre fibres, originals,
      .cons move moves, ordered, small, bounded => by
      change TracePayment anchor degree degree_eq budget parameterAt parameter_eq parameterLower allowance
        current entry fibre
        (.cons next nextFibre (ordered 0) (small 0) move
          (ParameterBudget.Trace.ofMoves budget parameterAt parameterLower next remaining
            (.cons nextFibre fibres) moves (fun index => ordered index.succ) (fun index => small index.succ)))
        (castWord (congrArg (List.cons next)
          (ParameterBudget.Trace.ofMoves_targets budget parameterAt parameterLower next remaining
            (.cons nextFibre fibres) moves (fun index => ordered index.succ) (fun index => small index.succ)).symm)
          (entries.1, entries.2))
      have pairRead := castWord_cons
        (ParameterBudget.Trace.ofMoves_targets budget parameterAt parameterLower next remaining
          (.cons nextFibre fibres) moves (fun index => ordered index.succ) (fun index => small index.succ)).symm
        entries.1 entries.2
      refine Eq.mpr (congrArg
        (fun stored : WordEntries (saved := saved) (payment := payment) (source := source)
            (coordinates := coordinates) (sheet := sheet) (requested := requested)
            (next :: (ParameterBudget.Trace.ofMoves budget parameterAt parameterLower next remaining
              (.cons nextFibre fibres) moves (fun index => ordered index.succ)
              (fun index => small index.succ)).targets) =>
          TracePayment anchor degree degree_eq budget parameterAt parameter_eq parameterLower allowance
            current entry fibre
            (.cons next nextFibre (ordered 0) (small 0) move
              (ParameterBudget.Trace.ofMoves budget parameterAt parameterLower next remaining
                (.cons nextFibre fibres) moves (fun index => ordered index.succ)
                (fun index => small index.succ))) stored) pairRead) ?_
      refine ⟨originals.1, (bounded.2.1 next.parameter bounded.1 (Basic.le_refl _)).trans paid, ?_⟩
      exact qFibres_payment anchor degree degree_eq budget parameterAt parameter_eq parameterLower
        ceiling allowance paid next entries.1 nextFibre remaining entries.2 fibres originals.2 moves
        (fun index => ordered index.succ) (fun index => small index.succ) bounded.2.2

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
