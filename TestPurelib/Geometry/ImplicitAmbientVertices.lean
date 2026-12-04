module

import Purelib.Geometry.Surfaces.Implicit.Mesh.Ambient
meta import Purelib.Geometry.Surfaces.Implicit.Mesh.Ambient
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field

/-! # Automatic ambient indexing of two adjacent partition leaves -/

namespace TestPurelib.Geometry.ImplicitAmbientVertices

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Implicit
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

/-- The first original appearances of the twelve vertices of the split unit cube. -/
private def expected : List (Vector3 Rational) :=
  [⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 1, 1⟩, ⟨1 / 2, 1, 1⟩, ⟨0, 1, 0⟩, ⟨1 / 2, 0, 1⟩,
    ⟨1 / 2, 0, 0⟩, ⟨1 / 2, 1, 0⟩, ⟨1, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 0, 0⟩, ⟨1, 1, 0⟩]

/-- Run the original checker and confirm a shared corner and that corner's equation sample. -/
private def checks : Bool :=
  let unit : Box := ⟨fun _ => ⟨0, 1, by decide⟩⟩
  let partition := Box.Partition.bisect [0] unit
  let automatic := AmbientVertices.ofPartition partition
  match automatic.proposal.verify with
  | .certified ambient _ =>
    if multiple : 1 < partition.leaves.length then
      let lowerLeaf := ⟨0, (Nat.zero_lt_succ 0).trans multiple⟩
      let upperLeaf := ⟨1, multiple⟩
      let lower := Fin.mkDivMod lowerLeaf (0 : Fin 6)
      let upper := Fin.mkDivMod upperLeaf (0 : Fin 6)
      let samples := ambient.sample (Sparse.atom 0)
      decide (List.ofFn ambient.proposal.positions = expected ∧
        ambient.proposal.corner lower 3 = ambient.proposal.corner upper 2 ∧
        (samples.readings lowerLeaf 0).value 3 = 1 / 2 ∧
        (samples.readings upperLeaf 0).value 2 = 1 / 2)
    else false
  | _ => false

#guard checks

end TestPurelib.Geometry.ImplicitAmbientVertices
