module

public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
public import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Enumeration
import Purelib.Data.List.OfFn.Basic

/-! # Reconnection of finite lifted turns on an original cyclic word -/

namespace Purelib.Geometry.Rational.Plane.Turn.Lifted

open Purelib.Data.Fin (Bijection)
open Purelib.Data.List.OfFn.Basic (map_ofFn)
open Purelib.Data.Rat.Fraction (Rational)

variable {parameter : Rational} {count : Nat}

/-- Reindexing the actual bounded occurrence table by its original bijection preserves the full signed sum. -/
public theorem sum_bijection (positive : 0 < parameter) (move : Bijection count count)
    (turn : Fin count → Lifted parameter) :
    let items := List.ofFn fun index : Fin count => index
    sum positive (fun index => turn (move.forward index)) items = sum positive turn items := by
  let items := List.ofFn fun index : Fin count => index
  let shift := fun index => turn (move.forward index)
  let read := sum positive (id : Lifted parameter → Lifted parameter)
  exact (sum_map positive id shift items).symm.trans
    ((congrArg read (map_ofFn (function := fun index : Fin count => index) (transform := shift))).trans
      ((sum_permutation positive id (move.ofFn_perm turn)).trans
        ((congrArg read (map_ofFn (function := fun index : Fin count => index) (transform := turn))).symm.trans
          (sum_map positive id turn items))))

/-- Splitting turns at alternating rays and rejoining them at the next original occurrence preserves the full sum.

The two sets of turns read the same oriented connectors. Only the second
connector of each rebuilt turn uses the index advanced by the given
bijection, so all connectors keep their original signed multiplicities.
-/
public theorem sum_reconnect (positive : 0 < parameter) (next : Bijection count count)
    (first last source target : Fin count → Lifted parameter)
    (opens : ∀ index, source index = compose (first index) (last index))
    (joins : ∀ index, target index = compose (last index) (first (next.forward index))) :
    let items := List.ofFn fun index : Fin count => index
    sum positive source items = sum positive target items := by
  let items := List.ofFn fun index : Fin count => index
  have original := sum_congr positive items source _ (fun index _ => opens index)
  have rebuilt := sum_congr positive items target _ (fun index _ => joins index)
  rw [sum_compose] at original rebuilt
  rw [sum_bijection positive next first] at rebuilt
  exact original.trans ((compose_comm _ _).trans rebuilt.symm)

end Purelib.Geometry.Rational.Plane.Turn.Lifted
