module

public import Purelib.Topology.Surface.Sewing.SewnEnergyBoundary
import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.ClosedWord.Periods
public import Purelib.Topology.Surface.Cut.ClosedCycles.Primitive.Energy
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Topology.Surface.Sewing.CutCycleChains
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # Scalar linearity on the same signed closed-cut paths -/

namespace Purelib.Topology.Surface.Sewing.SewnEnergyBoundary

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_swap sumFin_mul_left sumFin_congr_size)
open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (map)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply map_apply)
open Purelib.Integration.Energy.Polygon (energyPrimitivePoint)
open Purelib.LinearAlgebra.Gaussian.Energy
  (GaussianMatrix GaussianVector periodCombination periodPairingEnergy unnormalizedEnergyForm)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.LinearAlgebra.Matrix.Multiplication (vectorMatrix_apply)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle PrimitivePoint)
open Purelib.Topology.Surface.Sewing.CutCycleChains (CutCycleChain)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnEnergyCombination (EnergySurfaces combinedValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples (CachedSample)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)
open Purelib.Topology.Surface.Word.Pairing (linear)

variable {vertexCount faceCount dimension : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewnPatch faces} {localValues : Fin dimension → Fin faceCount → PrimitiveValues 3}

/-- Every signed closed-cut chain reads the exact coefficient action on its saved basis periods.

On each component path the endpoints are the original cut vertices.
Centering cancels in the signed increment and the two finite sums use
the same original integer coefficients and basis order.
-/
public theorem cycleIncrement_right_combined (surfaces : EnergySurfaces patch localValues)
    (coefficients : Fin dimension → Canonical)
    (chain : CutCycleChain patch.cut.vertexLabels
      (patch.cut.boundary.map (VertexSewing.OrientedEdge.map patch.cut.vertexLabels))) :
    (chain.increment (combinedValues surfaces coefficients)).right =
      sumFin (fun basis =>
        coefficients basis * (chain.increment (surfaces.get basis).energyValues).right) := by
  let delta (index : Fin chain.count) (basis : Fin dimension) :=
    let cycle := chain.cycles index
    (surfaces.get basis).sewn.values cycle.finish - (surfaces.get basis).sewn.values cycle.start
  have current (index : Fin chain.count) :
      ((chain.cycles index).increment (combinedValues surfaces coefficients)).right =
        sumFin (fun basis => coefficients basis * delta index basis) := by
    let cycle := chain.cycles index
    exact (congrArg PrimitivePoint.right (cycle.increment_eq (combinedValues surfaces coefficients))).trans
      (combinedValues_increment surfaces coefficients ⟨cycle.start, cycle.finish⟩)
  change sumFin (fun index => (chain.weights index : Canonical) *
    ((chain.cycles index).increment (combinedValues surfaces coefficients)).right) = _
  calc
    _ = sumFin (fun index => sumFin (fun basis =>
        (chain.weights index : Canonical) * (coefficients basis * delta index basis))) := by
      apply sumFin_congr
      intro index
      exact (congrArg ((chain.weights index : Canonical) * ·) (current index)).trans
        (sumFin_mul_left _ _).symm
    _ = sumFin (fun basis => sumFin (fun index =>
        (chain.weights index : Canonical) * (coefficients basis * delta index basis))) := sumFin_swap _
    _ = _ := by
      apply sumFin_congr
      intro basis
      have factors : sumFin (fun index =>
          (chain.weights index : Canonical) * (coefficients basis * delta index basis)) =
          sumFin (fun index => coefficients basis * ((chain.weights index : Canonical) * delta index basis)) :=
        sumFin_congr (fun _ => by ring1)
      exact factors.trans ((sumFin_mul_left _ _).trans
        (congrArg (coefficients basis * ·) ((surfaces.get basis).cycleIncrement_right chain).symm))

/-- A displayed matrix column acts on the same actual chain if its entries read the original basis chains.

The entry equations use the retained sewn basis surfaces. The exact
same coefficient vector acts on both the displayed column and the
homogeneous primitive on the closed cut.
-/
public theorem cycleIncrement_right_periodCombination (surfaces : EnergySurfaces patch localValues)
    (coefficients : GaussianVector dimension)
    (chain : CutCycleChain patch.cut.vertexLabels
      (patch.cut.boundary.map (VertexSewing.OrientedEdge.map patch.cut.vertexLabels)))
    (matrix : GaussianMatrix dimension) (column : Fin dimension)
    (entry : ∀ basis, matrix basis column = (chain.increment (surfaces.get basis).energyValues).right) :
    (chain.increment (combinedValues surfaces coefficients)).right = periodCombination coefficients matrix column := by
  have rows := sumFin_congr (fun basis => congrArg (coefficients basis * ·) (entry basis).symm)
  exact (cycleIncrement_right_combined surfaces coefficients chain).trans
    (rows.trans (vectorMatrix_apply coefficients matrix column).symm)

set_option cleanup.letToHave false in
/-- The exact displayed A/B matrices read the raw pairing of the same homogeneous cut sample.

The matrix entries use the original signed handle chains on each of
the retained basis surfaces. Both coefficient actions and the handle
area use those same readings, with the original pivot order unchanged.
-/
public theorem unnormalizedEnergyForm_eq_handleArea (surfaces : EnergySurfaces patch localValues)
    (coefficients : GaussianVector dimension)
    (prepared : ClosedCutWord.CyclePreparation patch.cut.vertexLabels patch.cut.boundary patch.cut.anchor)
    (count : prepared.2.1.2.pivots.length = dimension)
    {reading : prepared.2.2.PrimitiveSample (combinedValues surfaces coefficients)}
    (rows : prepared.2.2.IncrementRows reading)
    (a b : GaussianMatrix dimension)
    (entryA : ∀ basis column, a basis column =
      (((prepared.2.2.handle (Fin.cast count.symm column)).1).increment (surfaces.get basis).energyValues).right)
    (entryB : ∀ basis column, b basis column =
      (((prepared.2.2.handle (Fin.cast count.symm column)).2).increment (surfaces.get basis).energyValues).right) :
    unnormalizedEnergyForm coefficients a b = (rows.area prepared.2.1).im / 2 := by
  let direct := periodCombination coefficients a
  let transverse := periodCombination coefficients b
  let combined := combinedValues surfaces coefficients
  let periods := vectorOfFn fun index : Fin prepared.2.1.2.pivots.length =>
    (direct (Fin.cast count index), transverse (Fin.cast count index))
  have read (index : Fin prepared.2.1.2.pivots.length) :
      periods index = (((prepared.2.2.handle index).1.increment combined).right,
        ((prepared.2.2.handle index).2.increment combined).right) := by
    let column := Fin.cast count index
    let handle := prepared.2.2.handle index
    have roundTrip : Fin.cast count.symm column = index := Fin.ext rfl
    have aRead (basis : Fin dimension) :
        a basis column = (handle.1.increment (surfaces.get basis).energyValues).right :=
      (entryA basis column).trans (congrArg (fun slot =>
        ((prepared.2.2.handle slot).1.increment (surfaces.get basis).energyValues).right) roundTrip)
    have bRead (basis : Fin dimension) :
        b basis column = (handle.2.increment (surfaces.get basis).energyValues).right :=
      (entryB basis column).trans (congrArg (fun slot =>
        ((prepared.2.2.handle slot).2.increment (surfaces.get basis).energyValues).right) roundTrip)
    exact (vectorOfFn_apply _ index).trans (Prod.ext
      (cycleIncrement_right_periodCombination surfaces coefficients handle.1 a column aRead).symm
      (cycleIncrement_right_periodCombination surfaces coefficients handle.2 b column bRead).symm)
  have related (vertex : Fin patch.cut.count) :
      combined vertex = energyPrimitivePoint (combined vertex).right := by
    have value := combinedValues_energy surfaces coefficients vertex
    exact value.trans (congrArg energyPrimitivePoint (congrArg PrimitivePoint.right value).symm)
  have area := rows.periodPairingEnergy_eq_area periods read related
  apply Eq.trans ?_ area
  unfold unnormalizedEnergyForm periodPairingEnergy
  apply congrArg (fun value : Rational => value / 2)
  apply sumFin_congr_size count.symm
  intro column index same
  have restored : Fin.cast count index = column := Fin.ext same.symm
  have left : map Prod.fst periods index = direct column :=
    (map_apply Prod.fst periods index).trans ((congrArg Prod.fst (vectorOfFn_apply _ index)).trans
      (congrArg (fun slot => direct slot) restored))
  have right : map Prod.snd periods index = transverse column :=
    (map_apply Prod.snd periods index).trans ((congrArg Prod.snd (vectorOfFn_apply _ index)).trans
      (congrArg (fun slot => transverse slot) restored))
  exact (congrArg₂ (fun first last : Canonical => (last * conj first - first * conj last).im) left right).symm

end Purelib.Topology.Surface.Sewing.SewnEnergyBoundary
