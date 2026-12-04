module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.HomotopyCellLeafPlane
public import Purelib.Data.Fin
import Purelib.Data.Fin.Check
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Field

/-! # Recognize an entire original event facet of the sampled interpolation -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (Check divNat skipIndex skipIndex_ne)
open Purelib.Data.Rat.Fraction (Rational mul_left_cancel_of_nonzero)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (CheckedFaces Index)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {first last : box.Partition} {equation : Sparse Rational 3}
  {source : SectionVolume equation first} {target : SectionVolume equation last}
  {shared : CommonRefinement first last}

/-- Read the exact scalar of this original ambient cell corner at the chosen common clock. -/
@[expose] public def cornerValue (saved : Samples source target shared) (cell : Index shared.partition)
    (time : Rational) (slot : Fin 4) : Rational :=
  let entry := saved.readings.get (saved.ambient.proposal.corner cell slot)
  value entry.firstValue entry.lastValue time

set_option genInjectivity false in
/-- Exactly one original corner is nonzero, so the actual affine zero set is its opposite facet. -/
public structure ZeroFacet (saved : Samples source target shared) (cell : Index shared.partition)
    (time : Rational) where
  /-- The original corner outside the zero facet. -/
  opposite : Fin 4
  /-- The actual value at that corner is nonzero. -/
  nonzero : saved.cornerValue cell time opposite ≠ 0
  /-- Every other actual corner is identically zero at the selected event clock. -/
  vanishes : ∀ slot, slot ≠ opposite → saved.cornerValue cell time slot = 0

set_option genInjectivity false in
/-- The actual zero-facet test keeps either the facet or exact reasons it has a different zero support. -/
public inductive ZeroFacetOutcome (saved : Samples source target shared) (cell : Index shared.partition)
    (time : Rational) where
  /-- Exactly the finite original opposite facet is zero. -/
  | facet (receipt : ZeroFacet saved cell time)
  /-- Every actual corner value is zero. -/
  | allZero (zero : ∀ slot, saved.cornerValue cell time slot = 0)
  /-- Two distinct actual corners have nonzero values. -/
  | twoNonzero (first last : Fin 4) (different : first ≠ last)
      (firstValue : saved.cornerValue cell time first ≠ 0) (lastValue : saved.cornerValue cell time last ≠ 0)

/-- Locate the first nonzero original corner and test all others for exact equality to zero. -/
public def inspectZeroFacet (saved : Samples source target shared) (cell : Index shared.partition)
    (time : Rational) : ZeroFacetOutcome saved cell time := by
  let read := saved.cornerValue cell time
  match Check.check (fun slot => read slot = 0) with
  | .valid all => exact .allZero all
  | .invalid opposite nonzero =>
    let rest (slot : Fin 4) := slot.val = opposite.val ∨ read slot = 0
    letI : DecidablePred rest := fun slot => inferInstanceAs
      (Decidable (slot.val = opposite.val ∨ read slot = 0))
    match Check.check rest with
    | .valid others =>
      exact .facet ⟨opposite, nonzero, fun slot different =>
        (others slot).elim (fun same => (different (Fin.ext same)).elim) id⟩
    | .invalid another bad =>
      exact .twoNonzero opposite another (fun same => bad (.inl (congrArg Fin.val same.symm)))
        nonzero (fun zero => bad (.inr zero))

namespace ZeroFacet

variable {saved : Samples source target shared} {cell : Index shared.partition} {time : Rational}

/-- Read one original ambient vertex index of the actual zero facet in retained corner order. -/
public def vertex (receipt : ZeroFacet saved cell time) (slot : Fin 3) : Fin saved.ambient.proposal.count :=
  saved.ambient.proposal.corner cell (skipIndex receipt.opposite slot)

/-- Every displayed original facet vertex has zero value at the same selected time. -/
public theorem vertex_zero (receipt : ZeroFacet saved cell time) (slot : Fin 3) :
    let row := saved.readings.get (receipt.vertex slot)
    value row.firstValue row.lastValue time = 0 :=
  receipt.vanishes (skipIndex receipt.opposite slot) (skipIndex_ne receipt.opposite slot)

/-- A common weighted point is zero exactly when its weight at the omitted original corner is zero. -/
public theorem zero_iff (receipt : ZeroFacet saved cell time) (weights : Barycentric) :
    weights.affine (saved.cornerValue cell time) = 0 ↔ weights.weight receipt.opposite = 0 := by
  let read := saved.cornerValue cell time
  let outside := receipt.opposite
  have only : weights.affine read = weights.weight outside * read outside := by
    unfold Barycentric.affine
    refine (sumFin_congr (right := fun slot => if slot.val = outside.val then weights.weight slot * read slot else 0)
      fun slot => ?_).trans ?_
    · by_cases same : slot.val = outside.val
      · rw [ite_eq_left same]
      · rw [ite_eq_right same]
        change weights.weight slot * saved.cornerValue cell time slot = 0
        rw [receipt.vanishes slot (fun equal => same (congrArg Fin.val equal)), mul_zero]
    · have indexed (slot : Fin 4) : (if slot.val = outside.val then weights.weight slot * read slot else 0) =
          if slot = outside then weights.weight slot * read slot else 0 := by
        by_cases same : slot.val = outside.val
        · rw [ite_eq_left same, ite_eq_left (Fin.ext same)]
        · rw [ite_eq_right same, ite_eq_right (fun equal => same (congrArg Fin.val equal))]
      exact (sumFin_congr indexed).trans (sumFin_ite_eq outside (fun slot => weights.weight slot * read slot))
  rw [only]
  constructor
  · intro zero
    apply mul_left_cancel_of_nonzero receipt.nonzero
    exact (mul_comm _ _).trans (zero.trans (mul_zero _).symm)
  · intro absent
    rw [absent, zero_mul]

/-- Both original sampled interpolants vanish in blend exactly on the full actual common facet. -/
public theorem sampled_zero_iff (receipt : ZeroFacet saved cell time) (ready : LeafParents saved (divNat cell))
    (proper : box.Proper) (firstFaces : CheckedFaces first) (lastFaces : CheckedFaces last)
    (weights : Barycentric) :
    let point := Parent.pointAt (saved.cellCorners cell) weights
    let inside := saved.pointAt_inside cell weights
    value (source.affineValue (ready.firstAt proper point inside))
      (target.affineValue (ready.lastAt proper point inside)) time = 0 ↔ weights.weight receipt.opposite = 0 := by
  change _ = 0 ↔ _
  rw [ready.value_at cell proper firstFaces lastFaces weights time]
  exact
    (receipt.zero_iff weights)

end ZeroFacet
end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples
