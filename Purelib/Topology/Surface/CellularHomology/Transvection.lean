module

public import Purelib.Topology.Knot.Braid.Word.Basic
public import Purelib.Topology.Surface.CellularHomology
public import Purelib.Topology.Surface.CellularHomology.GenusOne.Transvection
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # Arbitrary-genus Picard–Lefschetz transvections on finite cellular homology

Defines signed multiplicity-`k` transvections along any integral vanishing cycle
`δ ∈ H₁(Σ_g; ℤ)` for arbitrary genus `g`, and proves their core symplectic laws:
composition, inversion, intersection preservation, vanishing-cycle invariance,
orthogonal-complement invariance, and exact specialization to genus-one
positive and negative transvections.
-/

public section

namespace Purelib.Topology.Surface.CellularHomology

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Vector.Basic
open Purelib.Topology.Knot.Braid

/-- Signed multiplicity-`k` transvection along `vanishing` in arbitrary genus `g`.

Sends `cycle` to `cycle + multiplicity * intersection cycle vanishing * vanishing`
coordinatewise on the standard `2g`-dimensional cellular homology space.
-/
@[expose] def transvection {genus : Nat} (multiplicity : Int)
    (vanishing cycle : FirstHomology genus) : FirstHomology genus :=
  vectorOfFn fun coordinate =>
    cycle coordinate + multiplicity * intersection cycle vanishing * vanishing coordinate

/-- Read any coordinate of a transvected homology class. -/
theorem transvection_apply {genus : Nat} (multiplicity : Int)
    (vanishing cycle : FirstHomology genus) (coordinate : Fin (genus + genus)) :
    transvection multiplicity vanishing cycle coordinate =
      cycle coordinate + multiplicity * intersection cycle vanishing * vanishing coordinate :=
  vectorOfFn_apply _ coordinate

/-- Every homology class has zero self-intersection. -/
theorem intersection_self {genus : Nat} (cycle : FirstHomology genus) :
    intersection cycle cycle = 0 := by
  unfold intersection
  rw [sumFin_congr (right := fun _ : Fin genus => (0 : Int)) (fun index => by ring1)]
  exact sumFin_zero

/-- Bilinearity of intersection on the left with respect to adding a scalar multiple. -/
theorem intersection_add_smul_left {genus : Nat} (scale : Int)
    (first second third : FirstHomology genus) :
    intersection (vectorOfFn fun i => first i + scale * second i) third =
      intersection first third + scale * intersection second third := by
  unfold intersection aCoefficient bCoefficient
  rw [← sumFin_mul_left, ← sumFin_add]
  apply sumFin_congr
  intro index
  rw [vectorOfFn_apply, vectorOfFn_apply]
  ring1

/-- Bilinearity of intersection on the right with respect to adding a scalar multiple. -/
theorem intersection_add_smul_right {genus : Nat} (scale : Int)
    (first second third : FirstHomology genus) :
    intersection first (vectorOfFn fun i => second i + scale * third i) =
      intersection first second + scale * intersection first third := by
  rw [intersection_skew, intersection_add_smul_left, intersection_skew second first,
    intersection_skew third first]
  ring1

/-- Zero multiplicity gives the identity operator on every homology class. -/
theorem transvection_zero {genus : Nat} (vanishing cycle : FirstHomology genus) :
    transvection 0 vanishing cycle = cycle := by
  apply vector_ext
  intro coordinate
  rw [transvection_apply]
  ring1

/-- Any transvection fixes every cycle orthogonal to the vanishing cycle. -/
theorem transvection_fixes_orthogonal {genus : Nat} (multiplicity : Int)
    {vanishing cycle : FirstHomology genus} (orthogonal : intersection cycle vanishing = 0) :
    transvection multiplicity vanishing cycle = cycle := by
  apply vector_ext
  intro coordinate
  rw [transvection_apply, orthogonal]
  ring1

/-- Any transvection fixes its own vanishing cycle. -/
theorem transvection_fixes_vanishing {genus : Nat} (multiplicity : Int)
    (vanishing : FirstHomology genus) :
    transvection multiplicity vanishing vanishing = vanishing :=
  transvection_fixes_orthogonal multiplicity (intersection_self vanishing)

/-- Any transvection preserves the intersection of a cycle with the vanishing cycle. -/
theorem intersection_transvection_vanishing {genus : Nat} (multiplicity : Int)
    (vanishing cycle : FirstHomology genus) :
    intersection (transvection multiplicity vanishing cycle) vanishing =
      intersection cycle vanishing := by
  unfold transvection
  rw [intersection_add_smul_left, intersection_self]
  ring1

/-- Composing two transvections along the same vanishing cycle adds their multiplicities. -/
theorem transvection_compose {genus : Nat} (first second : Int)
    (vanishing cycle : FirstHomology genus) :
    transvection second vanishing (transvection first vanishing cycle) =
      transvection (first + second) vanishing cycle := by
  apply vector_ext
  intro coordinate
  rw [transvection_apply, transvection_apply, transvection_apply,
    intersection_transvection_vanishing]
  ring1

/-- Negating the multiplicity gives a left inverse of the transvection. -/
theorem transvection_inverse_left {genus : Nat} (multiplicity : Int)
    (vanishing cycle : FirstHomology genus) :
    transvection (-multiplicity) vanishing (transvection multiplicity vanishing cycle) = cycle := by
  rw [transvection_compose, show multiplicity + -multiplicity = 0 by ring1, transvection_zero]

/-- Negating the multiplicity gives a right inverse of the transvection. -/
theorem transvection_inverse_right {genus : Nat} (multiplicity : Int)
    (vanishing cycle : FirstHomology genus) :
    transvection multiplicity vanishing (transvection (-multiplicity) vanishing cycle) = cycle := by
  rw [transvection_compose, show -multiplicity + multiplicity = 0 by ring1, transvection_zero]

/-- Every multiplicity-`k` transvection preserves the symplectic intersection pairing on `H₁(Σ_g; ℤ)`. -/
theorem transvection_preserves_intersection {genus : Nat} (multiplicity : Int)
    (vanishing left right : FirstHomology genus) :
    intersection (transvection multiplicity vanishing left)
        (transvection multiplicity vanishing right) =
      intersection left right := by
  unfold transvection
  rw [intersection_add_smul_left, intersection_add_smul_right, intersection_add_smul_right,
    intersection_self, intersection_skew vanishing right]
  ring1

/-- Multiplicity `+1` in genus one coincides with `GenusOne.Transvection.transvection`. -/
theorem transvection_one_eq_genusOne (vanishing cycle : GenusOne.Basic.Homology) :
    transvection 1 vanishing cycle = GenusOne.Transvection.transvection vanishing cycle := by
  apply vector_ext
  intro coordinate
  rw [transvection_apply, GenusOne.Transvection.transvection, vectorOfFn_apply]
  ring1

/-- Multiplicity `-1` in genus one coincides with `GenusOne.Transvection.inverseTransvection`. -/
theorem transvection_neg_one_eq_genusOne (vanishing cycle : GenusOne.Basic.Homology) :
    transvection (-1) vanishing cycle = GenusOne.Transvection.inverseTransvection vanishing cycle := by
  apply vector_ext
  intro coordinate
  rw [transvection_apply, GenusOne.Transvection.inverseTransvection, vectorOfFn_apply]
  ring1

/-! ## Arbitrary-genus hyperelliptic braid-chain action on `H₁(Σ_g; ℤ)` -/

/-- Difference of two homology classes in arbitrary genus `g`. -/
@[expose] def subHomology {genus : Nat} (left right : FirstHomology genus) : FirstHomology genus :=
  vectorOfFn fun coordinate => left coordinate - right coordinate

/-- Elementary vanishing cycle for the `index`-th adjacent branch transposition in genus `g`.

Matches `aCycle 0` and `bCycle 0` in genus one; in arbitrary genus `g`, even
indices `2k` select `aCycle k`, intermediate odd indices `2k + 1` (`k + 1 < g`)
select `bCycle k - bCycle (k + 1)`, the final odd index `2g - 1` selects
`bCycle (g - 1)`, and any higher even-degree index selects `aCycle (g - 1)`.
-/
@[expose] def chainVanishingCycle (genus index : Nat) : FirstHomology genus :=
  match genus with
  | 0 => zeroOneChain 0
  | g + 1 =>
    let k := index / 2
    if index % 2 = 0 then
      if hk : k < g + 1 then aCycle ⟨k, hk⟩ else aCycle (Fin.last g)
    else
      if hk1 : k + 1 < g + 1 then
        subHomology (bCycle ⟨k, Nat.lt_of_succ_lt hk1⟩) (bCycle ⟨k + 1, hk1⟩)
      else if hk : k < g + 1 then
        bCycle ⟨k, hk⟩
      else
        bCycle (Fin.last g)

/-- Signed transvection action of one adjacent braid generator on `H₁(Σ_g; ℤ)`. -/
@[expose] def actBraidGenerator (genus : Nat) {strands : Nat}
    (generator : Generator strands)
    (cycle : FirstHomology genus) : FirstHomology genus :=
  let signInt : Int := match generator.sign with
    | .positive => 1
    | .negative => -1
  transvection signInt (chainVanishingCycle genus generator.index.val) cycle

/-- Every adjacent braid generator preserves the genus-`g` symplectic intersection pairing. -/
theorem actBraidGenerator_preserves_intersection (genus : Nat) {strands : Nat}
    (generator : Generator strands)
    (left right : FirstHomology genus) :
    intersection (actBraidGenerator genus generator left) (actBraidGenerator genus generator right) =
      intersection left right :=
  transvection_preserves_intersection _ _ left right

/-- Reversing a braid generator gives the exact left inverse on `H₁(Σ_g; ℤ)`. -/
theorem actBraidGenerator_reverse_left (genus : Nat) {strands : Nat}
    (generator : Generator strands)
    (cycle : FirstHomology genus) :
    actBraidGenerator genus generator.reverse (actBraidGenerator genus generator cycle) = cycle := by
  cases generator with
  | mk index sign =>
    cases sign
    · exact transvection_inverse_left 1 (chainVanishingCycle genus index.val) cycle
    · exact transvection_inverse_right 1 (chainVanishingCycle genus index.val) cycle

/-- Reversing a braid generator gives the exact right inverse on `H₁(Σ_g; ℤ)`. -/
theorem actBraidGenerator_reverse_right (genus : Nat) {strands : Nat}
    (generator : Generator strands)
    (cycle : FirstHomology genus) :
    actBraidGenerator genus generator (actBraidGenerator genus generator.reverse cycle) = cycle := by
  cases generator with
  | mk index sign =>
    cases sign
    · exact transvection_inverse_right 1 (chainVanishingCycle genus index.val) cycle
    · exact transvection_inverse_left 1 (chainVanishingCycle genus index.val) cycle

/-- Traversal-ordered symplectic action of a finite braid word on `H₁(Σ_g; ℤ)`. -/
@[expose] def actBraidWord (genus : Nat) {strands : Nat} :
    Word strands → FirstHomology genus → FirstHomology genus
  | [], cycle => cycle
  | generator :: rest, cycle => actBraidWord genus rest (actBraidGenerator genus generator cycle)

/-- Concatenating braid words composes their homology actions in traversal order. -/
theorem actBraidWord_append (genus : Nat) {strands : Nat}
    (first second : Word strands) (cycle : FirstHomology genus) :
    actBraidWord genus (first ++ second) cycle =
      actBraidWord genus second (actBraidWord genus first cycle) := by
  induction first generalizing cycle with
  | nil => rfl
  | cons g rest ih => exact ih (actBraidGenerator genus g cycle)

/-- Every finite braid word preserves the genus-`g` symplectic intersection pairing. -/
theorem actBraidWord_preserves_intersection (genus : Nat) {strands : Nat}
    (word : Word strands) (left right : FirstHomology genus) :
    intersection (actBraidWord genus word left) (actBraidWord genus word right) =
      intersection left right := by
  induction word generalizing left right with
  | nil => rfl
  | cons g rest ih =>
    exact (ih _ _).trans (actBraidGenerator_preserves_intersection genus g left right)

/-- The inverse braid word gives the exact left inverse on `H₁(Σ_g; ℤ)`. -/
theorem actBraidWord_inverse_left (genus : Nat) {strands : Nat}
    (word : Word strands) (cycle : FirstHomology genus) :
    actBraidWord genus (Word.inverse word) (actBraidWord genus word cycle) = cycle := by
  induction word generalizing cycle with
  | nil => rfl
  | cons g rest ih =>
    rw [Word.inverse_cons, actBraidWord_append]
    change actBraidGenerator genus g.reverse
      (actBraidWord genus (Word.inverse rest) (actBraidWord genus rest (actBraidGenerator genus g cycle))) = cycle
    rw [ih (actBraidGenerator genus g cycle), actBraidGenerator_reverse_left]

/-- The inverse braid word gives the exact right inverse on `H₁(Σ_g; ℤ)`. -/
theorem actBraidWord_inverse_right (genus : Nat) {strands : Nat}
    (word : Word strands) (cycle : FirstHomology genus) :
    actBraidWord genus word (actBraidWord genus (Word.inverse word) cycle) = cycle := by
  have h := actBraidWord_inverse_left genus (Word.inverse word) cycle
  rw [Word.inverse_inverse] at h
  exact h

/-- Add two homology classes coordinatewise in arbitrary genus `g`. -/
@[expose] def addHomology {genus : Nat} (left right : FirstHomology genus) : FirstHomology genus :=
  vectorOfFn fun coordinate => left coordinate + right coordinate

/-- Scale a homology class by an integer coordinatewise in arbitrary genus `g`. -/
@[expose] def smulHomology {genus : Nat} (scale : Int) (cycle : FirstHomology genus) : FirstHomology genus :=
  vectorOfFn fun coordinate => scale * cycle coordinate

/-- Every transvection sends the zero homology class to zero. -/
theorem transvection_zero_cycle {genus : Nat} (multiplicity : Int) (vanishing : FirstHomology genus) :
    transvection multiplicity vanishing (zeroOneChain genus) = zeroOneChain genus := by
  have orth : intersection (zeroOneChain genus) vanishing = 0 := by
    unfold intersection aCoefficient bCoefficient zeroOneChain
    rw [sumFin_congr (right := fun _ : Fin genus => (0 : Int)) (fun index => by
      rw [vectorOfFn_apply, vectorOfFn_apply]; ring1)]
    exact sumFin_zero
  exact transvection_fixes_orthogonal multiplicity orth

/-- Every transvection is additive on `H₁(Σ_g; ℤ)`. -/
theorem transvection_linear_add {genus : Nat} (multiplicity : Int)
    (vanishing left right : FirstHomology genus) :
    transvection multiplicity vanishing (addHomology left right) =
      addHomology (transvection multiplicity vanishing left) (transvection multiplicity vanishing right) := by
  have hint : intersection (addHomology left right) vanishing =
      intersection left vanishing + intersection right vanishing := by
    unfold addHomology
    have h := intersection_add_smul_left 1 left right vanishing
    have heq : (vectorOfFn fun i => left i + 1 * right i) = vectorOfFn fun i => left i + right i := by
      apply vector_ext; intro i; rw [vectorOfFn_apply, vectorOfFn_apply]; ring1
    rw [heq] at h
    rw [h]; ring1
  apply vector_ext
  intro coordinate
  rw [transvection_apply, hint]
  unfold addHomology
  rw [vectorOfFn_apply, vectorOfFn_apply, transvection_apply, transvection_apply]
  ring1

/-- Every transvection commutes with integer scalar multiplication on `H₁(Σ_g; ℤ)`. -/
theorem transvection_linear_smul {genus : Nat} (multiplicity scale : Int)
    (vanishing cycle : FirstHomology genus) :
    transvection multiplicity vanishing (smulHomology scale cycle) =
      smulHomology scale (transvection multiplicity vanishing cycle) := by
  have hint : intersection (smulHomology scale cycle) vanishing =
      scale * intersection cycle vanishing := by
    unfold intersection aCoefficient bCoefficient smulHomology
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro index
    rw [vectorOfFn_apply, vectorOfFn_apply]
    ring1
  apply vector_ext
  intro coordinate
  rw [transvection_apply, hint]
  unfold smulHomology
  rw [vectorOfFn_apply, vectorOfFn_apply, transvection_apply]
  ring1

/-- Iterating a unit transvection `n` times equals the multiplicity-`n` transvection. -/
theorem transvection_iterate {genus : Nat} (vanishing : FirstHomology genus) :
    ∀ (count : Nat) (cycle : FirstHomology genus),
      Nat.iterate (transvection 1 vanishing) count cycle = transvection (count : Int) vanishing cycle
  | 0, cycle => (transvection_zero vanishing cycle).symm
  | count + 1, cycle => by
      change Nat.iterate (transvection 1 vanishing) count (transvection 1 vanishing cycle) = _
      rw [transvection_iterate vanishing count (transvection 1 vanishing cycle),
        transvection_compose]
      have hcast : (1 : Int) + (count : Int) = ((count + 1 : Nat) : Int) := by
        rw [Int.natCast_add]; ring1
      rw [hcast]

/-- Every finite braid word preserves addition on `H₁(Σ_g; ℤ)`. -/
theorem actBraidWord_linear_add (genus : Nat) {strands : Nat}
    (word : Word strands) (left right : FirstHomology genus) :
    actBraidWord genus word (addHomology left right) =
      addHomology (actBraidWord genus word left) (actBraidWord genus word right) := by
  induction word generalizing left right with
  | nil => rfl
  | cons g rest ih =>
    change actBraidWord genus rest (actBraidGenerator genus g (addHomology left right)) = _
    rw [actBraidGenerator, transvection_linear_add]
    exact ih _ _

/-- Every finite braid word fixes the zero homology class. -/
theorem actBraidWord_zero_cycle (genus : Nat) {strands : Nat} (word : Word strands) :
    actBraidWord genus word (zeroOneChain genus) = zeroOneChain genus := by
  induction word with
  | nil => rfl
  | cons g rest ih =>
    change actBraidWord genus rest (actBraidGenerator genus g (zeroOneChain genus)) = zeroOneChain genus
    rw [actBraidGenerator, transvection_zero_cycle]
    exact ih

end Purelib.Topology.Surface.CellularHomology

end
