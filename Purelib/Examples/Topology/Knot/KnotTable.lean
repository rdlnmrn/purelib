module

public import Purelib.Examples.Topology.Knot.Catalog
public import Purelib.Polynomial.Laurent.BivariateInt
public import Purelib.Polynomial.Laurent.Integer
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Braid.Markov
public import Purelib.Topology.Knot.Braid.TemperleyLieb
public import Purelib.Topology.Knot.Closure.Basic
public import Purelib.Topology.Knot.Closure.Orbits
public import Purelib.Topology.Knot.Invariants.Alexander
public import Purelib.Topology.Knot.Invariants.ArfAndVassiliev
public import Purelib.Topology.Knot.Invariants.Homfly
public import Purelib.Topology.Knot.Invariants.MortonFranksWilliams
public import Purelib.Topology.Knot.Invariants.Signature
public import Purelib.Topology.Knot.Invariants.SliceObstructions
public import Purelib.Topology.Knot.Manifold.Surgery
public import Purelib.Topology.Knot.Operations.ConnectedSum
public import Purelib.Topology.Knot.Operations.Satellite
public import Purelib.Topology.Knot.Surface.Seifert
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Pairwise
import Purelib.Tactic.QuotientFreeOmega

/-!
# Certified finite knot and link table

Assembles 20 canonical prime knots, composite knots, satellite knots, and classic links
(`0_1, 3_1, 3_1*, 4_1, 5_1, 5_2, 6_2, 6_3, 7_1, T(3,4), T(3,5), 3_1 # 3_1, 3_1 # 3_1*,
C_{2,1}(3_1), 2-unlink, 3-unlink, Hopf+, Hopf-, Whitehead, Borromean`), computes their
combined constructive invariant profile (`KnotProfile`), and proves constructively that all
`20 × 19 / 2 = 190` distinct pairs are pairwise non-Markov-equivalent.
-/

namespace Purelib.Examples.Topology.Knot.KnotTable

open Purelib.Data.List.OfFn
open Purelib.Examples.Topology.Knot.Catalog
open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.BivariateInt
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Braid.TemperleyLieb
open Purelib.Topology.Knot.Closure.Orbits
open Purelib.Topology.Knot.Invariants.Alexander
open Purelib.Topology.Knot.Invariants.ArfAndVassiliev
open Purelib.Topology.Knot.Invariants.Homfly
open Purelib.Topology.Knot.Invariants.MortonFranksWilliams
open Purelib.Topology.Knot.Invariants.Signature
open Purelib.Topology.Knot.Invariants.SliceObstructions
open Purelib.Topology.Knot.Manifold.Surgery
open Purelib.Topology.Knot.Operations.ConnectedSum
open Purelib.Topology.Knot.Operations.Satellite
open Purelib.Topology.Knot.Surface.Seifert

public section

/-! ## Multi-invariant profile record -/

set_option genInjectivity false in
/-- Geometric and topological complexity bounds computed from a braid closure `c`. -/
structure KnotBounds where
  /-- Number of link components. -/
  components : Nat
  /-- Morton–Franks–Williams braid index lower bound. -/
  braidIndexBound : Nat
  /-- Kauffman–Murasugi–Thistlethwaite crossing-number lower bound. -/
  crossingBound : Nat
  /-- Canonical braid Seifert surface genus. -/
  canonicalGenus : Nat
  /-- Murasugi–Tristram 4-ball (slice) genus lower bound `|σ| / 2`. -/
  sliceGenusBound : Nat

set_option genInjectivity false in
/-- Scalar numeric and slice-obstruction invariants computed from a braid closure `c`. -/
structure KnotNumericInvariants where
  /-- Knot/link determinant `|Δ(-1)|`. -/
  det : Nat
  /-- Murasugi–Trotter signature `σ(c)`. -/
  signature : Int
  /-- Markov-invariant Arf invariant (`v₂ mod 2`). -/
  arf : Bool
  /-- Degree-2 Vassiliev invariant `v₂(c)`. -/
  v2 : Int
  /-- Degree-3 chiral Vassiliev invariant `v₃(c)`. -/
  v3 : Int
  /-- Casson invariant of `(-1)`-Dehn surgery `S³_{-1}(c)`. -/
  cassonNeg1 : Int
  /-- Order `|H₁(Σ_3(c); ℤ)|` of the 3-fold branched cyclic cover. -/
  cover3Order : Nat
  /-- Whether `c` passes all three slice obstructions (`σ = 0`, `Arf = 0`, `det = □`). -/
  passesSlice : Bool

set_option genInjectivity false in
/-- Polynomial invariants computed from a braid closure `c`. -/
structure KnotPolynomials where
  /-- Symmetrized Alexander polynomial `Δ_c(t)`. -/
  alexander : LaurentInt
  /-- Conway polynomial `∇_c(z)`. -/
  conway : LaurentInt
  /-- Markov-invariant Jones polynomial `V_c(A)`. -/
  jones : LaurentInt
  /-- Bivariate HOMFLY-PT polynomial `P_c(v, z)`. -/
  homfly : BivLaurentInt

set_option genInjectivity false in
/-- Unified constructive invariant profile computed from any braid closure `c`. -/
structure KnotProfile where
  /-- Geometric and topological complexity bounds. -/
  bounds : KnotBounds
  /-- Scalar numeric, Vassiliev, cover, and slice-obstruction invariants. -/
  numeric : KnotNumericInvariants
  /-- Alexander, Conway, Jones, and HOMFLY-PT polynomial invariants. -/
  polynomials : KnotPolynomials

/-- Compute the complete constructive `KnotProfile` of any braid closure `c`, computing each
expensive polynomial/matrix invariant (`braidJones`, `homflyPoly`, `alexanderSymmetric`,
`knotSignature`) at most once. -/
@[expose] def computeProfile (c : Closure) : KnotProfile :=
  let j := braidJones c
  let h := homflyPoly c
  let alex := alexanderSymmetric c
  let sig := knotSignature c
  let v2Val := vassiliev2OfJones j
  let arfVal := decide (Int.emod v2Val 2 ≠ 0)
  let detVal := (Integer.evalNegOne alex).natAbs
  { bounds :=
      { components := componentCount c
        braidIndexBound := bivVSpan h / 2 + 1
        crossingBound := (Integer.span j + 3) / 4
        canonicalGenus := seifertGenus c
        sliceGenusBound := sig.natAbs / 2 }
    numeric :=
      { det := detVal
        signature := sig
        arf := arfVal
        v2 := v2Val
        v3 := vassiliev3OfJones j
        cassonNeg1 := -v2Val
        cover3Order := branchedCoverOrderOfPoly 3 alex
        passesSlice := decide (sig = 0) && !arfVal && isPerfectSquare detVal }
    polynomials :=
      { alexander := alex
        conway := BivariateInt.toConway h
        jones := j
        homfly := h } }

/-! ## Canonical 20-entry knot and link table -/

/-- Composite granny knot `3_1 # 3_1`. -/
@[expose] def grannyKnot : Closure := connectedSum rightTrefoil rightTrefoil
/-- Composite ribbon/square knot `3_1 # 3_1*`. -/
@[expose] def squareKnot : Closure := connectedSum rightTrefoil leftTrefoil
/-- Determinant-1 satellite knot `C_{2, 1}(3_1)` (`0`-framed `(2, 1)`-cable of the trefoil). -/
@[expose] def satelliteCable21Trefoil : Closure := cableZeroFramed 2 1 rightTrefoil

/-- Indexed table of 20 canonical knots and links. -/
@[expose] def canonicalTable : Fin 20 → Closure
  | ⟨0, _⟩ => unknot
  | ⟨1, _⟩ => rightTrefoil
  | ⟨2, _⟩ => leftTrefoil
  | ⟨3, _⟩ => figureEight
  | ⟨4, _⟩ => cinquefoil
  | ⟨5, _⟩ => knot5_2
  | ⟨6, _⟩ => knot6_2
  | ⟨7, _⟩ => knot6_3
  | ⟨8, _⟩ => knot7_1
  | ⟨9, _⟩ => torus34
  | ⟨10, _⟩ => torus35
  | ⟨11, _⟩ => grannyKnot
  | ⟨12, _⟩ => squareKnot
  | ⟨13, _⟩ => satelliteCable21Trefoil
  | ⟨14, _⟩ => unlink2
  | ⟨15, _⟩ => unlink3
  | ⟨16, _⟩ => hopfPos
  | ⟨17, _⟩ => hopfNeg
  | ⟨18, _⟩ => whitehead
  | ⟨19, _⟩ => borromean
  | ⟨_ + 20, h⟩ => False.elim (by omega0)

/-- All 20 canonical entries have pairwise distinct Markov-invariant Jones polynomials. -/
theorem canonicalTable_jones_injective :
    ∀ i j : Fin 20, i ≠ j → braidJones (canonicalTable i) ≠ braidJones (canonicalTable j) := by
  let f : Fin 20 → LaurentInt := fun k => braidJones (canonicalTable k)
  have hList : (List.ofFn f).Pairwise (· ≠ ·) := by decide +kernel
  have hLen : (List.ofFn f).length = 20 := Basic.length_ofFn
  intro i j hNe
  have hi : i.val < (List.ofFn f).length := hLen.symm ▸ i.isLt
  have hj : j.val < (List.ofFn f).length := hLen.symm ▸ j.isLt
  have hGetI : (List.ofFn f)[i.val]'hi = f i := Basic.getElem_ofFn f i hi
  have hGetJ : (List.ofFn f)[j.val]'hj = f j := Basic.getElem_ofFn f j hj
  cases Nat.decLt i.val j.val with
  | isTrue hLt =>
      have hDiff := Purelib.Data.List.Pairwise.pairwise_getElem hList i.val j.val hi hj hLt
      rw [hGetI, hGetJ] at hDiff
      exact hDiff
  | isFalse hGe =>
      have hGt : j.val < i.val := by
        have hValNe : i.val ≠ j.val := fun h => hNe (Fin.ext h)
        omega0
      have hDiff := Purelib.Data.List.Pairwise.pairwise_getElem hList j.val i.val hj hi hGt
      rw [hGetJ, hGetI] at hDiff
      exact fun hEq => hDiff hEq.symm

/-- **Full Pairwise Markov Classification of the 20-Entry Knot & Link Table**:
every two distinct entries `i ≠ j` in `canonicalTable` are constructively proved NOT
Markov-equivalent (all `190` pairs certified with zero axioms). -/
theorem canonicalTable_pairwise_markov_distinct (i j : Fin 20) (hNe : i ≠ j) :
    ¬ Markov.Equivalent (canonicalTable i) (canonicalTable j) :=
  fun hEq => canonicalTable_jones_injective i j hNe (braidJones_markov hEq)

end

end Purelib.Examples.Topology.Knot.KnotTable
