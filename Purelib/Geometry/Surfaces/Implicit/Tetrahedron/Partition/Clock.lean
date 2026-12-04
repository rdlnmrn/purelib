module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition
import Purelib.Data.Fin
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.List.Minimum

/-! # A common clock floor for the original resolved tetrahedral crossings -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Data.Fin (divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.List.Minimum (positiveMinimum positiveMinimum_pos positiveMinimum_le_of_mem)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open TetrahedronInspection (Inspection)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}

/-- Read the original clock floor of a mixed inspection or the neutral bound one. -/
private def localClockFloor {child : Box} {cell : Fin 6} : Inspection equation child cell → Rational
  | .mixed _ attempt => attempt.clockFloor
  | .oneSide _ _ _ _ _ | .gridZero _ _ _ => 1

/-- Every resolved inspection provides a positive entry to the common bound. -/
private theorem localClockFloor_pos {child : Box} {cell : Fin 6} (inspection : Inspection equation child cell)
    (ready : inspection.Resolved) : 0 < localClockFloor inspection := by
  cases inspection with
  | mixed _ _ => exact ready.clockPositive
  | oneSide _ _ _ _ _ => exact (by decide +kernel : (0 : Rational) < 1)
  | gridZero _ _ _ => exact (by decide +kernel : (0 : Rational) < 1)

/-- Compute a single floor from the original clock bounds already retained throughout the partition. -/
public def clockFloor (volume : SectionVolume equation partition) : Rational :=
  positiveMinimum (List.ofFn fun packed : Fin (partition.leaves.length * 6) =>
    localClockFloor ((volume.get (divNat packed)).get (modNat packed)))

/-- A resolved section volume has positive common clock floor. -/
public theorem clockFloor_pos (volume : SectionVolume equation partition) (ready : ∀ leaf, volume.LeafResolved leaf) :
    0 < volume.clockFloor := by
  apply positiveMinimum_pos
  intro value member
  obtain ⟨packed, exactValue⟩ := mem_ofFn.mp member
  rw [← exactValue]
  exact localClockFloor_pos _ (ready (divNat packed) (modNat packed))

/-- Every original admitted location has clock floor at least the volume's computed floor. -/
public theorem FiberLocation.clockFloor_ge {volume : SectionVolume equation partition} {point : Fin 3 → Rational}
    (location : FiberLocation volume point) : volume.clockFloor ≤ location.attempt.clockFloor := by
  let packed := Fin.mkDivMod location.leaf location.tetrahedron.index
  have member : localClockFloor ((volume.get (divNat packed)).get (modNat packed)) ∈
      List.ofFn (fun packed : Fin (partition.leaves.length * 6) =>
        localClockFloor ((volume.get (divNat packed)).get (modNat packed))) := mem_ofFn.mpr ⟨packed, rfl⟩
  have floor := positiveMinimum_le_of_mem member
  change volume.clockFloor ≤ localClockFloor ((volume.get (divNat packed)).get (modNat packed)) at floor
  rw [show divNat packed = location.leaf from divNat_mkDivMod _ _,
    show modNat packed = location.tetrahedron.index from modNat_mkDivMod _ _,
    location.crossing.original] at floor
  exact floor

end Purelib.Geometry.Surfaces.Implicit.SectionVolume
