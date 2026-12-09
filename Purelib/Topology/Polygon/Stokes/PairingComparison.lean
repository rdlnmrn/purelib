module

public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Topology.Polygon.Stokes
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Topology.Surface.Boundary.HandleAreaBounds

/-! # Entrywise comparison of finite symplectic pairings -/

namespace Purelib.Topology.Polygon.Stokes

open Purelib.Algebra.FiniteSum.Fin (sumFin_sub)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Purelib.Data.Gaussian.Norm.Sum.Indexed (normSq_sumFin_le)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra (Matrix)
open Purelib.Topology.Surface.Boundary.HandleAreaBounds.PrimitivePoint (area_difference_bound)

/-- Uniform entry errors pay the difference between the two basis-pair readings.

The norm bound applies to the original A/B entries. Each original handle
uses the oriented area of its two coordinate pairs, and the ordered sum
retains all of those handles with their original column count.
-/
public theorem symplecticPairing_difference_bound {size : Nat}
    (a b changedA changedB : Matrix Canonical size) {magnitude error : Rational}
    (nonnegative : 0 ≤ magnitude) (errorNonnegative : 0 ≤ error) (small : error ≤ 1)
    (aBound : ∀ row cycle, normSq (a row cycle) ≤ magnitude)
    (bBound : ∀ row cycle, normSq (b row cycle) ≤ magnitude)
    (aError : ∀ row cycle, normSq (changedA row cycle - a row cycle) ≤ error)
    (bError : ∀ row cycle, normSq (changedB row cycle - b row cycle) ≤ error)
    (first last : Fin size) :
    normSq (symplecticPairing changedA changedB first last - symplecticPairing a b first last) ≤
      (size : Rational) ^ 2 * (32 * (magnitude + 1) * error) := by
  unfold symplecticPairing
  rw [← sumFin_sub]
  apply normSq_sumFin_le
  intro cycle
  change normSq (edgeArea ⟨changedA first cycle, changedA last cycle⟩ ⟨changedB first cycle, changedB last cycle⟩ -
    edgeArea ⟨a first cycle, a last cycle⟩ ⟨b first cycle, b last cycle⟩) ≤ _
  apply area_difference_bound nonnegative errorNonnegative small
  · exact ⟨by simpa only [normSq_eq_canonical, PrimitivePoint.sub] using aBound first cycle,
      by simpa only [normSq_eq_canonical, PrimitivePoint.sub] using aBound last cycle⟩
  · exact ⟨by simpa only [normSq_eq_canonical, PrimitivePoint.sub] using bBound first cycle,
      by simpa only [normSq_eq_canonical, PrimitivePoint.sub] using bBound last cycle⟩
  · exact ⟨by simpa only [normSq_eq_canonical, PrimitivePoint.sub] using aError first cycle,
      by simpa only [normSq_eq_canonical, PrimitivePoint.sub] using aError last cycle⟩
  · exact ⟨by simpa only [normSq_eq_canonical, PrimitivePoint.sub] using bError first cycle,
      by simpa only [normSq_eq_canonical, PrimitivePoint.sub] using bError last cycle⟩

end Purelib.Topology.Polygon.Stokes
