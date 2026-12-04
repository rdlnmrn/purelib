module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootCell
import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootIncidence
import Purelib.LinearAlgebra.SpectralFlow.Clusters.RootFibre
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventZero

/-! Bounded execution of an original join's retained cell preparations. -/

public section

namespace TestPurelib.LinearAlgebra.Matrix.RootJoinCheck

open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.SpectralFlow.Clusters
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Roots.Certificate (ExactRoot)

/-- Inspect unresolved zero-budget endpoint fibres at one exact incidence. -/
@[noinline] private def checkZeroBudgetIncidence {n : Nat} {first next : RawPiece n}
    {prepared : PathMeshAttempts (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) [first, next]}
    {value : Purelib.Data.Rat.Fraction.Rational}
    (incidences : ExactIncidences (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) prepared value)
    (index : Fin incidences.occurrences.length) : IO Unit := do
  let fibres : Option (OwnerFibre (incidences.prepared index).leftBoundary.spectrum
      (spectralRectangle (-2) 2 1 (by decide) (by decide)) 0 ×
      ((upper : RationalSpectrum ([first, next].get (incidences.occurrences.get index).1)
          (incidences.occurrences.get index).cell.upper) ×
        OwnerFibre upper (spectralRectangle (-2) 2 1 (by decide) (by decide)) 0)) :=
    incidences.endpointFibres (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) index
  match fibres with
  | none => throw (IO.userError "paid zero-budget incidence lost its endpoint fibres")
  | some (firstFibre, ⟨_, lastFibre⟩) =>
    unless firstFibre.val.length == 1 && lastFibre.val.length == 1 &&
        firstFibre.unresolved.length == 1 && lastFibre.unresolved.length == 1 do
      throw (IO.userError "zero-budget incidence lost its unresolved spectral owners")

/-- Inspect both original zero-budget cell preparations selected at a checked join. -/
@[noinline] def checkExhausted {n : Nat} {first next : RawPiece n}
    (chain : Chain [first, next])
    (prepared : PathMeshAttempts (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) [first, next])
    (endpoint : first.stop = 1 / 16) : IO Unit := by
  let polynomial : GaussianPolynomial := ⟨[1, ⟨-(1 / 16), 0⟩]⟩
  let candidate : ExactRoot polynomial := ⟨⟨1 / 16, 0⟩, by decide +kernel⟩
  have originalJoin : ExactRootJoin candidate chain := by
    cases chain with
    | cons _ _ _ _ _ =>
      apply ExactRootJoin.here
      change (⟨1 / 16, 0⟩ : Purelib.Data.Gaussian.Basic.Canonical) = ⟨first.stop, 0⟩
      rw [endpoint]
  let retained := prepared.atRootJoin (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
    (by decide) 1 (by decide) (by constructor <;> decide +kernel) originalJoin
  let firstAttempt := prepared.firstPreparation (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
    (by decide) 1 (by decide) (by constructor <;> decide +kernel)
  let lastAttempt := prepared.lastPreparation (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
    (by decide) 1 (by decide) (by constructor <;> decide +kernel) chain
  let index : Fin [first, next].length := ⟨1, by change 1 < 2; decide⟩
  let mesh := (prepared.meshes (by decide) 0 (by decide) 1 (by decide)
    (by constructor <;> decide +kernel)).atIndex index
  have member : mesh.head ∈ mesh.cells := mesh.head_mem
  let indexedAttempt := (prepared.indexPreparation (by decide) 0 (by decide) 1 (by decide)
    (by constructor <;> decide +kernel) index).atCell (by decide) 0 (by decide) 1 (by decide)
      (by constructor <;> decide +kernel) mesh.head member
  let incidences := prepared.exactIncidences (epsilon := 1) (by decide) 0 (left := -2) (right := 2)
    (by decide) 1 (by decide) (by constructor <;> decide +kernel) candidate.point.re
  have both := PieceMeshes.exactRootJoin_incidences
    (prepared.meshes (by decide) 0 (by decide) 1 (by decide) (by constructor <;> decide +kernel)) originalJoin
  let _ := both
  exact do
    unless (incidences.occurrences.map fun occurrence => (occurrence.1.val, occurrence.2.val)) ==
        [(0, 0), (1, 0)] do
      throw (IO.userError "exact join incidence lost an original cell")
    for index in List.ofFn (fun index : Fin incidences.occurrences.length => index) do
      checkZeroBudgetIncidence incidences index
      unless (incidences.prepared index).outcome.counts == none do
        throw (IO.userError "exact incidence lost an exhausted cached preparation")
    unless retained.val.firstCell.upper == 1 / 16 && retained.val.nextCell.lower == 1 / 16 &&
        retained.val.firstPrepared.outcome.counts == none && retained.val.nextPrepared.outcome.counts == none &&
        firstAttempt.outcome.counts == none && lastAttempt.outcome.counts == none &&
        indexedAttempt.outcome.counts == none do
      throw (IO.userError "root join selection lost its incident cells or exhausted preparations")

/-- Inspect the endpoint owner fibres retained at one exact incidence. -/
@[noinline] private def checkPaidIncidence {n : Nat} {first next : RawPiece n}
    {prepared : PathMeshAttempts (epsilon := 1) (by decide) 1 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) [first, next]}
    {value : Purelib.Data.Rat.Fraction.Rational}
    (incidences : ExactIncidences (epsilon := 1) (by decide) 1 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) prepared value)
    (index : Fin incidences.occurrences.length) : IO Unit := do
  let fibres : Option (OwnerFibre (incidences.prepared index).leftBoundary.spectrum
      (spectralRectangle (-2) 2 1 (by decide) (by decide)) 1 ×
      ((upper : RationalSpectrum ([first, next].get (incidences.occurrences.get index).1)
          (incidences.occurrences.get index).cell.upper) ×
        OwnerFibre upper (spectralRectangle (-2) 2 1 (by decide) (by decide)) 1)) :=
    incidences.endpointFibres (epsilon := 1) (by decide) 1 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) index
  match reading : fibres with
  | none => (throw (IO.userError "paid exact incidence lost its endpoint fibres") : IO Unit)
  | some (firstFibre, ⟨upper, lastFibre⟩) =>
    unless firstFibre.val.length == 1 && lastFibre.val.length == 1 &&
        firstFibre.inside.length == 1 && lastFibre.inside.length == 1 do
      throw (IO.userError "paid exact incidence lost its characteristic owners")
    for firstEntry in firstFibre.val do
      for lastEntry in lastFibre.val do
        have coverage := incidences.endpointFibres_covers (epsilon := 1) (by decide) 1
          (left := -2) (right := 2) (by decide) 1 (by decide) (by constructor <;> decide +kernel)
          index firstFibre upper lastFibre reading firstEntry.1 lastEntry.1
        let _ := coverage
    pure ()

/-- Locate the original event-time zero from the actual determinant factor and incident cell. -/
@[noinline] def checkEventZero {first next : RawPiece 1}
    (prepared : PathMeshAttempts (epsilon := 1) (by decide) 1 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) [first, next]) : IO Unit := do
  let incidences := prepared.exactIncidences (epsilon := 1) (by decide) 1 (left := -2) (right := 2)
    (by decide) 1 (by decide) (by constructor <;> decide +kernel) 0
  unless (incidences.occurrences.map fun occurrence => (occurrence.1.val, occurrence.2.val)) == [(0, 0)] do
    throw (IO.userError "event zero lost its original incident cell")
  for slot in List.ofFn (fun slot : Fin incidences.occurrences.length => slot) do
    let piece := [first, next].get (incidences.occurrences.get slot).1
    let inventory := PieceDeterminantInventory.prepare piece
    match observed : inventory.isolation.result with
    | .positive preprocessing factors nonempty pairwise =>
      unless factors.length == 1 do
        throw (IO.userError "event zero lost its determinant factor")
      for index in List.ofFn (fun index : Fin factors.length => index) do
        match branch : (factors.get index).result with
        | .linear root degree =>
          if real : root.point.im = 0 then
            if atValue : root.point.re = 0 then
              let event := incidences.eventZero (epsilon := 1) (by decide) 1 (left := -2) (right := 2)
                (by decide) 1 (by decide) (by constructor <;> decide +kernel)
                slot inventory observed index root degree branch real atValue
              let spectralIndex := event.location.index
              let sample := (resultReal event.spectrum.result event.spectrum.readbacks spectralIndex).sample 0
              unless event.factorIndex.val == index.val && event.root.point == root.point &&
                  resultMultiplicity event.spectrum.result spectralIndex == 1 &&
                  decide (sample.re = 0 ∧ sample.im = 0) do
                throw (IO.userError "event zero did not retain its original spectral root")
            else throw (IO.userError "event factor root has the wrong real parameter")
          else throw (IO.userError "event factor root is not real")
        | .higher _ _ => throw (IO.userError "expected the original linear determinant factor")
    | _ => throw (IO.userError "event determinant isolation was not positive")

/-- Inspect endpoint fibres of both actual paid exact-root join incidences. -/
@[noinline] def checkPaid {n : Nat} {first next : RawPiece n}
    (prepared : PathMeshAttempts (epsilon := 1) (by decide) 1 (left := -2) (right := 2)
      (by decide) 1 (by decide) (by constructor <;> decide +kernel) [first, next]) : IO Unit := do
  let incidences := prepared.exactIncidences (epsilon := 1) (by decide) 1 (left := -2) (right := 2)
    (by decide) 1 (by decide) (by constructor <;> decide +kernel) (1 / 16)
  unless (incidences.occurrences.map fun occurrence => (occurrence.1.val, occurrence.2.val)) ==
      [(0, 0), (1, 0)] do
    throw (IO.userError "paid exact join lost its original incidences")
  for index in List.ofFn (fun index : Fin incidences.occurrences.length => index) do
    checkPaidIncidence incidences index

end TestPurelib.LinearAlgebra.Matrix.RootJoinCheck
