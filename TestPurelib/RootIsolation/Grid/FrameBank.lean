module

import Purelib.RootIsolation.Grid.FrameBank
import Purelib.Data.Gaussian.Basic

/-! Certified cache lookup keeps the first original dependent payload at
duplicate coordinates. A missing coordinate alone calls the supplied builder. -/

namespace TestPurelib.RootIsolation.Grid.FrameBank

open Purelib.Data
open Purelib.RootIsolation.Grid.FrameBank

/-- A tagged payload with the same original coordinate retained in its dependent type. -/
private def Family (point : Gaussian.Basic.Canonical) : Type :=
  Nat × {retained : Gaussian.Basic.Canonical // retained = point}

/-- Distinct original payload tags at a duplicated coordinate and one other retained coordinate. -/
private def cache : List (Entry Family) :=
  [⟨0, 7, 0, rfl⟩, ⟨0, 8, 0, rfl⟩, ⟨1, 10, 1, rfl⟩]

/-- A fresh payload at an actually absent query coordinate. -/
private def make (point : Gaussian.Basic.Canonical) (_absent : point ∉ cache.map Entry.point) : Family point :=
  ⟨99, point, rfl⟩

/-- A duplicate-coordinate hit keeps the first original payload and skips the fresh builder. -/
private theorem first_duplicate_payload : (Entry.lookupOrBuild 0 cache (make 0)).1 = 7 := by rfl

/-- The original certified lookup still unfolds to the same first retained dependent payload. -/
private theorem original_lookup_payload :
    (Entry.lookup 0 cache
      (show (0 : Gaussian.Basic.Canonical) ∈ cache.map Entry.point from List.mem_cons_self)).1 = 7 := by
  unfold Entry.lookup
  rfl

/-- Lookup after an initial miss keeps the original other-coordinate payload. -/
private theorem retained_tail_payload : (Entry.lookupOrBuild 1 cache (make 1)).1 = 10 := by rfl

/-- Only a complete coordinate miss returns the fresh builder's payload. -/
private theorem missing_payload : (Entry.lookupOrBuild 2 cache (make 2)).1 = 99 := by rfl

end TestPurelib.RootIsolation.Grid.FrameBank
