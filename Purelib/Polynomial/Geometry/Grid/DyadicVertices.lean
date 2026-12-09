module

public import Purelib.Polynomial.Geometry.Grid.ClearGrid
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.Refinement
import Purelib.Data.List.Deduplicate
import Purelib.Data.List.Flatten

/-!
# The coordinate support of the full retained dyadic clear grid

All original closed cell corner words are concatenated at the same dyadic
depth. The canonical coordinate list keeps each used planar vertex once.
-/

public section

namespace Purelib.Polynomial.Geometry.Grid.ClearGrid

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition

variable {polynomial : ClearPath.GaussianPolynomial} {ambient : Box}

/-- Enumerate the distinct actual dyadic corner coordinates of every original Cartesian cell. -/
def dyadicVertices (grid : ClearGrid polynomial ambient) (depth : Nat) : List Canonical :=
  Deduplicate.deduplicateCandidates
    (grid.cells.flatMap fun cell => PreparedBoxPartitions.cornerPoints depth cell.box)

/-- The full dyadic vertex list covers exactly the corners of some original retained cell. -/
theorem mem_dyadicVertices_iff (grid : ClearGrid polynomial ambient) (depth : Nat) (point : Canonical) :
    point ∈ grid.dyadicVertices depth ↔
      ∃ cell ∈ grid.cells, point ∈ PreparedBoxPartitions.cornerPoints depth cell.box :=
  (Deduplicate.mem_deduplicateCandidates point _).trans Flatten.mem_flatMap

/-- Every actual full-grid dyadic coordinate occurs once in the finite enumeration. -/
theorem dyadicVertices_nodup (grid : ClearGrid polynomial ambient) (depth : Nat) :
    (grid.dyadicVertices depth).Nodup :=
  Deduplicate.deduplicateCandidates_nodup _

end Purelib.Polynomial.Geometry.Grid.ClearGrid
