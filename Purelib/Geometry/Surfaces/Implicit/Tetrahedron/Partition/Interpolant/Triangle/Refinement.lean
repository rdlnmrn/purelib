module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Triangle
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Vector.Dependent

/-! # Restrict an exact transfer to a checked convex source child -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.TriangleTransfer

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Location TriangleLocation trianglePoint)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {partition other : box.Partition} {equation : Sparse Rational 3}
  {volume : SectionVolume equation partition} {next : SectionVolume equation other} {proper : box.Proper}
  {leaf childLeaf : Fin partition.leaves.length} {corners children : Fin 3 → Fin 3 → Rational}
  {original : TriangleLocation partition leaf corners} {direction : Fin 3 → Rational}

/-- Restrict an existing accepted transfer by the child triangle's actual convex parent coordinates.

The inherited target tetrahedron keeps the same original index. The
new target points and line steps are read from the accepted parent
transfer, using the same unchanged direction on each child corner.
-/
@[expose] public def refine (saved : TriangleTransfer volume next proper original direction)
    (child : TriangleLocation partition childLeaf children) (weights : Fin 3 → Fin 3 → Rational)
    (nonnegative : ∀ corner parent, 0 ≤ weights corner parent) (total : ∀ corner, sumFin (weights corner) = 1)
    (readback : ∀ corner axis, trianglePoint corners (weights corner) axis = children corner axis)
    (sourceZero : ∀ corner, volume.affineValue ⟨childLeaf, (child.atCorner proper corner).val⟩ = 0) :
    { result : TriangleTransfer volume next proper child direction //
      result.targetLeaf = saved.targetLeaf ∧ result.target.val.index = saved.target.val.index } := by
  let shift (corner : Fin 3) := saved.stepAt (weights corner)
  let steps := (DependentVector.ofFn shift).get
  let row (corner : Fin 3) := DependentVector.ofFn (trianglePoint saved.targetPoints (weights corner))
  let points := DependentVector.ofFn row
  let projected (corner axis : Fin 3) := (points.get corner).get axis
  have pointRead (corner axis : Fin 3) :
      projected corner axis = trianglePoint saved.targetPoints (weights corner) axis :=
    (congrArg (fun values : DependentVector (fun _ : Fin 3 => Rational) => values.get axis)
      (DependentVector.ofFn_get row corner)).trans (DependentVector.ofFn_get _ axis)
  have moved (corner axis : Fin 3) :
      projected corner axis = children corner axis + steps corner * direction axis := by
    have stepRead : steps corner = saved.stepAt (weights corner) := DependentVector.ofFn_get shift corner
    rw [pointRead, stepRead]
    exact (saved.pointAt_eq (weights corner) axis).trans
      (congrArg (fun value => value + saved.stepAt (weights corner) * direction axis) (readback corner axis))
  let target (corner : Fin 3) := saved.target.atWeights proper (weights corner) (nonnegative corner) (total corner)
  let positions (corner : Fin 3) :
      { found : (other.leaves.get saved.targetLeaf).TetrahedronLocation (projected corner) //
        found.index = saved.target.val.index } :=
    let location : Location other (trianglePoint saved.targetPoints (weights corner)) :=
      ⟨saved.targetLeaf, (target corner).val⟩
    ⟨(location.ofEqualCoordinates (fun axis => (pointRead corner axis).symm)).2, (target corner).property⟩
  have zeros (corner : Fin 3) : next.affineValue ⟨saved.targetLeaf, (positions corner).val⟩ = 0 :=
    saved.target_zero_at (weights corner) (nonnegative corner) (total corner)
  exact ⟨ofCorners volume next proper child direction steps moved saved.target.val.index positions sourceZero zeros,
    ofCorners_owner volume next proper child direction steps moved saved.target.val.index positions sourceZero zeros⟩

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.TriangleTransfer
