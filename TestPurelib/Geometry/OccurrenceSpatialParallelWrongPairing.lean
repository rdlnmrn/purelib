module

import Purelib.Examples.Geometry.ParallelEdgeSurface

/-! # Wrong pairing of parallel original cells

The two forward entries and their inverse entries are exchanged on the
original four-face owner. Equal endpoint labels still pass incidence, but the
original submitted link order detects the changed pairing.
-/

namespace TestPurelib.Geometry.OccurrenceSpatialParallelWrongPairing

open Purelib.Examples.Geometry.ParallelEdgeSurface
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Topology.Surface.Triangulation

/-- Exchange the two original forward slots while retaining all other entries. -/
private def swappedSlots (index : Fin 12) : Fin 12 :=
  if index.val = 0 then 2 else if index.val = 6 then 0 else slots index

/-- Exchange their inverse entries while retaining all other entries. -/
private def swappedCorners (index : Fin 12) : Fin 12 :=
  if index.val = 0 then 6 else if index.val = 2 then 0 else corners index

/-- The modified tables belong to the original parallel-edge owner. -/
private def swapped : Gluing owner := Gluing.ofMaps swappedSlots swappedCorners

/-- The changed entries exchange the two distinct original forward slots. -/
private theorem swappedEntries :
    swappedSlots 0 = 2 ∧ swappedSlots 6 = 0 ∧
    swappedCorners 0 = 6 ∧ swappedCorners 2 = 0 := ⟨rfl, rfl, rfl, rfl⟩

/-- Both inverse laws and all oriented endpoint labels survive the exchange. -/
private theorem incidenceAccepted : (prepareOccurrence swapped).Accepted := by
  change True
  exact True.intro

/-- The checker returns the actual original-owner incidence certificate. -/
private theorem incidence : OccurrenceIncidence swapped :=
  (prepareOccurrence swapped).value incidenceAccepted

/-- The original orders reject the exchanged pairing at an adjacency check. -/
private theorem rejected :
    (match Occurrence.prepareSpatial swapped orders positions with
    | .link _ vertex (.adjacency index _) _ => vertex.val = 0 ∧ index.val = 0
    | _ => False) := by
  exact ⟨rfl, rfl⟩

end TestPurelib.Geometry.OccurrenceSpatialParallelWrongPairing
