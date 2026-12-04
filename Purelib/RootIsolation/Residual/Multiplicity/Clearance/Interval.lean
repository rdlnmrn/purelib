module

public import Purelib.RootIsolation.Residual.Multiplicity.Clearance
public import Purelib.Riemann.RootContinuation.CoherentRoot.Interval
import Purelib.Data.Fin
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Decision of real interval avoidance by the original multiplicity factors

Linear factors supply exact coefficient roots. Each nonlinear factor inspects
the actual retained degree-sized isolation in original order. Full avoidance
returns the precise per-factor refinements required by regional clearance;
an obstruction retains its original factor, track and real placement.
-/

namespace Purelib.RootIsolation.Residual.Multiplicity.Clearance

open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Positive (PositiveEntry)
open Purelib.Polynomial.Dense.Gaussian.Squarefree (Decomposition)
open Purelib.Riemann.RootContinuation

set_option genInjectivity false in
/-- An original factor root on the closed real interval. -/
public inductive IntervalRoot {entry : PositiveEntry} (interval : Bounds) : Factor entry → Type 1 where
  /-- The exact coefficient root of the retained linear factor lies on the interval. -/
  | linear {degree} {data : Roots.Linear.RootData entry.part.polynomial} {inverseNorm} {inverseNorm_eq}
      (inside : (Box.Interval.intervalBox interval).Contains data.point) :
      IntervalRoot interval (.linear degree data inverseNorm inverseNorm_eq)
  /-- The actual original squarefree root track has an exact real interval placement. -/
  | higher {degree} {prepared : FTA.Squarefree.Preparation ⟨entry.part.squarefree, degree⟩}
      (index : Fin prepared.boxes.isolation.tracks.length)
      (root : CoherentRoot.CertifiedName (prepared.boxes.isolation.tracks.get index))
      (placement : CoherentRoot.Interval.Root root interval) : IntervalRoot interval (.higher degree prepared)

constructive_injectivity IntervalRoot

/-- Inspect a finite dependent family in order, retaining either its actual results or an indexed obstruction. -/
private def collect :
    {size : Nat} → {success : Fin size → Type u} → {obstruction : Fin size → Type v} →
    ((index : Fin size) → Sum (success index) (obstruction index)) →
    Sum ((index : Fin size) → success index) ((index : Fin size) × obstruction index)
  | 0, _, _, _ => .inl (fun index => Fin.elim0 index)
  | _ + 1, _, _, observe =>
      match observe 0 with
      | .inr found => .inr ⟨0, found⟩
      | .inl first =>
          match collect (fun index => observe index.succ) with
          | .inr ⟨index, found⟩ => .inr ⟨index.succ, found⟩
          | .inl rest => .inl (Purelib.Data.Fin.casesDependent first rest)

/-- Inspect the retained linear root or the original nonlinear factor tracks. -/
private def inspectFactor {entry : PositiveEntry} (factor : Factor entry) (interval : Bounds) :
    Sum (FactorApart factor (Box.Interval.intervalBox interval)) (IntervalRoot interval factor) := by
  cases factor with
  | linear _ data _ _ =>
    if inside : (Box.Interval.intervalBox interval).Contains data.point then
      exact .inr (.linear inside)
    else
      exact .inl ⟨inside⟩
  | higher degree prepared =>
    let input : FTA.Squarefree.Input entry.part.polynomial := ⟨entry.part.squarefree, degree⟩
    match collect (fun index =>
      let root := CoherentRoot.certifiedName (prepared.boxes.isolation.tracks.get index) input.degreePositive
      match CoherentRoot.Interval.locate root input.toPositive interval with
      | .apart _ current _ strict separated => Sum.inl (⟨current, strict, separated⟩ :
          {state : _ // state.box.StrictInterior (prepared.boxes.isolation.tracks.get index).initial.box ∧
            state.box.Separated (Box.Interval.intervalBox interval)})
      | .root found => Sum.inr (⟨root, found⟩ :
          (root : CoherentRoot.CertifiedName (prepared.boxes.isolation.tracks.get index)) ×
            CoherentRoot.Interval.Root root interval)) with
    | .inl apart => exact .inl apart
    | .inr ⟨index, root, found⟩ => exact .inr (.higher index root found)

/-- Decide interval avoidance from the same retained complete multiplicity preparation.

The finite scan consumes the original factor order and the actual isolation
of each nonlinear factor. Full avoidance supplies the exact witnesses for
`ofPreparation`. Otherwise the original obstructing factor index retains
either an exact scalar root or a named algebraic root on the interval.
-/
public def inspectInterval {polynomial : CoefficientPolynomial} {decomposition : Decomposition polynomial}
    (prepared : Preparation decomposition) (interval : Bounds) :
    Sum ((index : Fin prepared.entries.length) →
      FactorApart (prepared.factors.get index) (Box.Interval.intervalBox interval))
      ((index : Fin prepared.entries.length) × IntervalRoot interval (prepared.factors.get index)) :=
  collect (fun index => inspectFactor (prepared.factors.get index) interval)

end Purelib.RootIsolation.Residual.Multiplicity.Clearance
