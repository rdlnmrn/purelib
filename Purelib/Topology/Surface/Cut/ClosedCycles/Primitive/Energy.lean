module

public import Purelib.Topology.Surface.Cut.ClosedCycles.Primitive.IncrementRows
public import Purelib.LinearAlgebra.Gaussian.Energy
public import Purelib.Integration.Energy.Polygon
import Purelib.Topology.Surface.Cut.CoordinatePairing
import Purelib.Topology.Surface.Sewing.CutCycleChains
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.Ring

/-! # Energy of the original signed chain increments -/

namespace Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.Normalization.Cycles.IncrementRows

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Vector (map)
open Purelib.Data.Vector.Basic (map_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Gaussian.Basic.Canonical (conj_sub)
open Purelib.Data.Gaussian.Norm.Sum.Indexed (sumFin_eq_gaussianSum)
open Purelib.Data.List.OfFn.Basic (ofFn_map_cast)
open Purelib.Integration.Energy.Polygon (energyPrimitivePoint)
open Purelib.LinearAlgebra.Gaussian.Energy (periodPairingEnergy sumFin_im)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint edgeArea)
open Purelib.Topology.Surface.Boundary.HandleAreaBounds (sampledHandleArea)
open Purelib.Topology.Surface.Cut.CoordinatePairing (linear_energyPrimitivePoint)
open Purelib.Topology.Surface.Sewing.CutCycleChains (CutCycleChain)
open Purelib.Topology.Surface.Word.Pairing (linear_values_congr)

variable {source target : Nat} {labels : Fin source → Fin target} {edges : List (OrientedEdge source)}
  {retained : ClosedCutWord labels edges} {normal : retained.Normalization} {anchor : Fin source}
  {primitive : Fin source → PrimitivePoint} {cycles : normal.Cycles anchor}

/-- A signed chain of conjugate/value points retains the energy point of its scalar increment. -/
private theorem chain_energy {ambient : List (OrientedEdge target)}
    (chain : CutCycleChain labels ambient)
    (related : ∀ vertex, primitive vertex = energyPrimitivePoint (primitive vertex).right) :
    chain.increment primitive = energyPrimitivePoint (chain.increment primitive).right := by
  let scalar (index : Fin chain.count) :=
    let cycle := chain.cycles index
    (primitive cycle.finish).right - (primitive cycle.start).right
  have endpoint (index : Fin chain.count) :
      (chain.cycles index).increment primitive = energyPrimitivePoint (scalar index) := by
    let cycle := chain.cycles index
    have read := (cycle.increment_eq primitive).trans
      (congrArg₂ PrimitivePoint.sub (related cycle.finish) (related cycle.start))
    exact read.trans
      (congrArg (fun val => PrimitivePoint.mk val (scalar index)) (conj_sub _ _).symm)
  have linear := (linear_values_congr chain.weights endpoint).trans
    (linear_energyPrimitivePoint chain.weights scalar)
  exact linear.trans (congrArg energyPrimitivePoint (congrArg PrimitivePoint.right linear).symm)

set_option cleanup.letToHave false in
/-- The original signed rows give the raw period energy of their two displayed scalar banks.

Both period banks use the same retained pivot order. Conjugate/value
point readings make the oriented handle determinant the original
skew pairing, at the same finite primitive sample.
-/
public theorem periodPairingEnergy_eq_area {reading : cycles.PrimitiveSample primitive}
    (rows : cycles.IncrementRows reading)
    (periods : Purelib.Data.Vector (Canonical × Canonical) normal.2.pivots.length)
    (reads : ∀ index, periods index =
      (((cycles.handle index).1.increment primitive).right,
        ((cycles.handle index).2.increment primitive).right))
    (related : ∀ vertex, primitive vertex = energyPrimitivePoint (primitive vertex).right) :
    periodPairingEnergy (map Prod.fst periods) (map Prod.snd periods) = (rows.area normal).im / 2 := by
  let pivots := normal.2.pivots
  let value := fun pivot => edgeArea (rows.first pivot) (rows.last pivot)
  have each (index : Fin pivots.length) :
      value (pivots[index.val]'index.isLt) =
        (periods index).2 * conj (periods index).1 -
          (periods index).1 * conj (periods index).2 := by
    let pivot := pivots[index.val]'index.isLt
    let handle := cycles.handle index
    have cached := rows.handle_eq index
    have scalar := reads index
    have first : rows.first pivot = energyPrimitivePoint (periods index).1 :=
      cached.1.symm.trans ((chain_energy handle.1 related).trans
        (congrArg energyPrimitivePoint (congrArg Prod.fst scalar).symm))
    have last : rows.last pivot = energyPrimitivePoint (periods index).2 :=
      cached.2.symm.trans ((chain_energy handle.2 related).trans
        (congrArg energyPrimitivePoint (congrArg Prod.snd scalar).symm))
    change edgeArea (rows.first pivot) (rows.last pivot) = _
    rw [first, last]
    unfold edgeArea energyPrimitivePoint
    ring1
  have area : rows.area normal =
      sumFin (fun index =>
        (periods index).2 * conj (periods index).1 -
          (periods index).1 * conj (periods index).2) := by
    rw [rows.area_eq, sampledHandleArea]
    change gaussianSum (pivots.map value) = _
    rw [← ofFn_map_cast pivots rfl value, ← sumFin_eq_gaussianSum]
    exact sumFin_congr each
  rw [area, sumFin_im]
  unfold periodPairingEnergy
  apply congrArg (fun value : Rational => value / 2)
  apply sumFin_congr
  intro index
  rw [map_apply, map_apply]

end Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.Normalization.Cycles.IncrementRows
