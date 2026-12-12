module

public import Purelib.Curves.Legendre.Periods.Jets.Source.Path.Covered
public import Purelib.Curves.Legendre.Periods.Jets.Source.Path.Prepared.Primitive
public import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests.Covered
import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests

open Purelib.Roots.SquareRoot.Continuation

/-! # Retained comparisons for covered primitive requests

Each comparison attaches the original request's primitive to the
supplied prepared parent in the original request order.
-/

public section

attribute [local irreducible] CertifiedSquareRoot.rawRoot

namespace Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents

open Purelib
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Path.Gaussian.Lifted.Basic (LiftedPoint LiftedPath)
open Purelib.Integration.Path.Primitive.PrimitiveEdge
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (LocalRequest RequestedParents)

variable {parameter : Canonical} {frame : Paths.Frame parameter} {basis : Differential 1} {count floor : Nat}
    {baseStart baseFinish : LiftedPoint 2} {original : LiftedPath 2 baseStart baseFinish} {stage : Nat}
    {targets : CellEndpoints.Targets original stage}

/-- The exact per-parent source comparison caches on the given requests' original patches.

The factory is independent of the proof spelling of the unique genus-one
holomorphic exponent. Each actual comparison retains its source model and
original primitive; empty words have only their empty product.
-/
@[expose] def RequestComparisons {target : Rational} :
    {parents : List (CenteredEdge (Fibre.frameCurve frame) basis)} →
    (requests : RequestedParents count target parents) →
    PreparedParents (parameter := parameter) (frame := frame) requests.covered floor targets → Type := by
  intro parents requests
  induction requests with
  | nil => exact fun _prepared => PUnit
  | cons request _tail rest =>
      intro prepared
      dsimp only [RequestedParents.covered] at prepared
      exact {value : Primitive.Comparison prepared.1.preparation.cell.models.valueZero.model //
        ∀ zero : basis.exponent = 0, value = prepared.1.primitiveComparison zero request.patchPrimitive} ×
        rest prepared.2

section RequestFold

universe u

variable {target : Rational}
variable {motive : ∀ {parents : List (CenteredEdge (Fibre.frameCurve frame) basis)},
  RequestedParents count target parents → Type u}

/-- Fold the original request spine while allowing the current entry to consume its exact delayed tail. -/
private def foldRequests (empty : motive .nil)
    (step : ∀ {parent : CenteredEdge (Fibre.frameCurve frame) basis}
      {parents : List (CenteredEdge (Fibre.frameCurve frame) basis)}
      (request : LocalRequest parent count target) (tail : RequestedParents count target parents),
      (Unit → motive tail) → motive (.cons request tail)) :
    ∀ {parents : List (CenteredEdge (Fibre.frameCurve frame) basis)}
      (requests : RequestedParents count target parents), motive requests
  | _, .nil => empty
  | _, .cons request tail => step request tail (fun _ => foldRequests empty step tail)
termination_by structural _ requests => requests

end RequestFold

/-- Compile each same retained primitive once against its actual source model, then retain the original tail. -/
def compareRequests {target : Rational} :
    {parents : List (CenteredEdge (Fibre.frameCurve frame) basis)} →
    (requests : RequestedParents count target parents) →
    (prepared : PreparedParents (parameter := parameter) (frame := frame) requests.covered floor targets) →
      RequestComparisons requests prepared :=
  foldRequests (basis := basis) (count := count) (target := target)
    (motive := fun {_parents} requests =>
      (prepared : PreparedParents (parameter := parameter) (frame := frame) requests.covered floor targets) →
        RequestComparisons requests prepared)
    (fun _prepared => PUnit.unit)
    (fun request _tail following prepared => by
      dsimp only [RequestedParents.covered] at prepared
      have zero : basis.exponent = 0 := by
        change basis.index.val = 0
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ basis.index.isLt)
      let first : {value : Primitive.Comparison prepared.1.preparation.cell.models.valueZero.model //
          ∀ zero : basis.exponent = 0, value = prepared.1.primitiveComparison zero request.patchPrimitive} :=
        ⟨prepared.1.primitiveComparison zero request.patchPrimitive, fun _ => rfl⟩
      exact (first, following () prepared.2))

end Purelib.Curves.Legendre.Periods.Jets.Source.Cell.PreparedParents

end
