module

public import Purelib.LinearAlgebra.Matrix.Integral.Kernel
public import Purelib.Polynomial.Laurent.Integer
public import Purelib.Topology.Knot.Braid.Artin
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Braid.Markov
public import Purelib.Topology.Knot.Braid.TemperleyLieb
public import Purelib.Topology.Knot.Diagram.Basic
public import Purelib.Topology.Knot.Diagram.Reidemeister
public import Purelib.Topology.Knot.Invariants.Alexander
public import Purelib.Topology.Knot.Invariants.Homfly
import Purelib.Topology.Knot.Invariants.Homfly.Markov
public import Purelib.Topology.Knot.Invariants.Jones
public import Purelib.Topology.Knot.Surface.Seifert
import Purelib.Data.Int.Arithmetic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Arf invariant, Vassiliev finite-type invariants (`v₂`, `v₃`), and Jones span

Implements four independent constructive definitions of the Arf invariant:
1. `seifertArf` / `seifertArfCounts`: the Brown–Arf democratic count of the mod-2 Seifert
   quadratic form `q(x) = xᵀ V x (mod 2)` over `𝔽₂^{b₁}` using the exact Collins Seifert matrix,
2. `conwayArf`: Robertello–Conway `c₂(∇_K) mod 2` (proved Artin-invariant),
3. `detArf`: Levine's determinant criterion `det(K) ≡ ±3 [mod 8]` (proved Artin-invariant),
4. `vassilievArf`: `v₂(K) mod 2` from the Markov-invariant Jones polynomial (proved full
   Markov-invariant).

Also implements the primitive Vassiliev finite-type invariants `vassiliev2` (`v₂`, mirror-even)
and `vassiliev3` (`v₃`, mirror-odd — the lowest-degree chiral finite-type knot invariant) both
on braid closures (full Markov invariance) and on planar link diagrams (full Reidemeister
invariance and proved general mirror laws `diagramVassiliev2_mirror` and
`diagramVassiliev3_mirror`), together with the Laurent span (`Integer.span`) and crossing-number
lower bound `crossingLowerBound`.
-/

namespace Purelib.Topology.Knot.Invariants.ArfAndVassiliev

open Purelib.Data.Int
open Purelib.LinearAlgebra.Matrix.Integral.Kernel
open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Braid.TemperleyLieb
open Purelib.Topology.Knot.Diagram.Basic
open Purelib.Topology.Knot.Diagram.Reidemeister
open Purelib.Topology.Knot.Invariants.Alexander
open Purelib.Topology.Knot.Invariants.Homfly
open Purelib.Topology.Knot.Invariants.Homfly.Markov
open Purelib.Topology.Knot.Invariants.Jones
open Purelib.Topology.Knot.Surface.Seifert

public section

/-! ## Moments and Vassiliev finite-type invariants `v₂` and `v₃` -/

/-- Second moment `M₂(p) = ∑ c_e · e²` of a term list `p` (evaluated in the Kauffman `A`
variable where `t = A⁻⁴`). -/
@[expose] def moment2List : List (Int × Int) → Int
  | [] => 0
  | (e, c) :: rest => c * (e * e) + moment2List rest

/-- Third moment `M₃(p) = ∑ c_e · e³` of a term list `p`. -/
@[expose] def moment3List : List (Int × Int) → Int
  | [] => 0
  | (e, c) :: rest => c * (e * e * e) + moment3List rest

/-- Second moment `M₂(p) = ∑ c_e · e²` of a `LaurentInt`. -/
@[expose] def moment2 (p : LaurentInt) : Int :=
  moment2List p.terms

/-- Third moment `M₃(p) = ∑ c_e · e³` of a `LaurentInt`. -/
@[expose] def moment3 (p : LaurentInt) : Int :=
  moment3List p.terms

private theorem moment2List_append :
    ∀ xs ys : List (Int × Int), moment2List (xs ++ ys) = moment2List xs + moment2List ys
  | [], ys => by change moment2List ys = 0 + moment2List ys; omega0
  | (e, c) :: rest, ys => by
      change c * (e * e) + moment2List (rest ++ ys) =
        (c * (e * e) + moment2List rest) + moment2List ys
      rw [moment2List_append rest ys]; omega0

private theorem moment3List_append :
    ∀ xs ys : List (Int × Int), moment3List (xs ++ ys) = moment3List xs + moment3List ys
  | [], ys => by change moment3List ys = 0 + moment3List ys; omega0
  | (e, c) :: rest, ys => by
      change c * (e * e * e) + moment3List (rest ++ ys) =
        (c * (e * e * e) + moment3List rest) + moment3List ys
      rw [moment3List_append rest ys]; omega0

private theorem moment2List_invertTerms :
    ∀ xs : List (Int × Int), moment2List (invertTerms xs) = moment2List xs
  | [] => rfl
  | (e, c) :: rest => by
      change moment2List (invertTerms rest ++ [(-e, c)]) = c * (e * e) + moment2List rest
      rw [moment2List_append, moment2List_invertTerms rest]
      change moment2List rest + (c * ((-e) * (-e)) + 0) = c * (e * e) + moment2List rest
      rw [Arithmetic.neg_mul_neg]; omega0

private theorem moment3List_invertTerms :
    ∀ xs : List (Int × Int), moment3List (invertTerms xs) = -moment3List xs
  | [] => rfl
  | (e, c) :: rest => by
      change moment3List (invertTerms rest ++ [(-e, c)]) = -(c * (e * e * e) + moment3List rest)
      rw [moment3List_append, moment3List_invertTerms rest]
      change -moment3List rest + (c * ((-e) * (-e) * (-e)) + 0) =
        -(c * (e * e * e) + moment3List rest)
      rw [Arithmetic.neg_mul_neg, Arithmetic.mul_neg, Arithmetic.mul_neg]
      omega0

/-- Variable inversion `A ↦ A⁻¹` preserves the second moment `moment2`. -/
theorem moment2_invertVar (p : LaurentInt) :
    moment2 (invertVar p) = moment2 p :=
  moment2List_invertTerms p.terms

/-- Variable inversion `A ↦ A⁻¹` negates the third moment `moment3`. -/
theorem moment3_invertVar (p : LaurentInt) :
    moment3 (invertVar p) = -moment3 p :=
  moment3List_invertTerms p.terms

/-- Primitive degree-2 Vassiliev invariant `v₂(p) = -M₂(p) / 96` extracted from a knot Jones
polynomial `p ∈ ℤ[A, A⁻¹]` (where `t = A⁻⁴` gives `V(e^x) = 1 - 3 v₂ x² - 6 v₃ x³ + O(x⁴)`). -/
@[expose] def vassiliev2OfJones (p : LaurentInt) : Int :=
  truncDivNat (-(moment2 p)) 96

/-- Primitive degree-3 Vassiliev invariant `v₃(p) = M₃(p) / 2304` extracted from a knot Jones
polynomial `p ∈ ℤ[A, A⁻¹]` (the lowest-degree chiral finite-type knot invariant). -/
@[expose] def vassiliev3OfJones (p : LaurentInt) : Int :=
  truncDivNat (moment3 p) 2304

/-- Degree-2 Vassiliev invariant `v₂(c)` of a braid closure `c`, via `braidJones`. -/
@[expose] def vassiliev2 (c : Closure) : Int :=
  vassiliev2OfJones (braidJones c)

/-- Degree-3 Vassiliev invariant `v₃(c)` of a braid closure `c`, via `braidJones`. -/
@[expose] def vassiliev3 (c : Closure) : Int :=
  vassiliev3OfJones (braidJones c)

/-- Degree-2 Vassiliev invariant `v₂(D)` of an oriented planar link diagram `D`. -/
@[expose] def diagramVassiliev2 (D : LinkDiagram) : Int :=
  vassiliev2OfJones (jones D)

/-- Degree-3 Vassiliev invariant `v₃(D)` of an oriented planar link diagram `D`. -/
@[expose] def diagramVassiliev3 (D : LinkDiagram) : Int :=
  vassiliev3OfJones (jones D)

/-- Full Markov invariance of `vassiliev2`. -/
theorem vassiliev2_markov {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    vassiliev2 c₁ = vassiliev2 c₂ := by
  unfold vassiliev2
  rw [braidJones_markov hEq]

/-- Full Markov invariance of `vassiliev3`. -/
theorem vassiliev3_markov {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    vassiliev3 c₁ = vassiliev3 c₂ := by
  unfold vassiliev3
  rw [braidJones_markov hEq]

/-- Full Reidemeister I/II/III invariance of `diagramVassiliev2`. -/
theorem diagramVassiliev2_reidemeister {D₁ D₂ : LinkDiagram}
    (hEq : Diagram.Reidemeister.Equivalent D₁ D₂) :
    diagramVassiliev2 D₁ = diagramVassiliev2 D₂ := by
  unfold diagramVassiliev2
  rw [jones_equivalent hEq]

/-- Full Reidemeister I/II/III invariance of `diagramVassiliev3`. -/
theorem diagramVassiliev3_reidemeister {D₁ D₂ : LinkDiagram}
    (hEq : Diagram.Reidemeister.Equivalent D₁ D₂) :
    diagramVassiliev3 D₁ = diagramVassiliev3 D₂ := by
  unfold diagramVassiliev3
  rw [jones_equivalent hEq]

/-- Mirror symmetry of the braid-closure degree-2 Vassiliev invariant:
`v₂(c*) = v₂(c)` for every braid closure `c`. -/
theorem vassiliev2_mirror (c : Closure) :
    vassiliev2 (Markov.mirror c) = vassiliev2 c := by
  unfold vassiliev2 vassiliev2OfJones
  rw [braidJones_mirror, moment2_invertVar]

/-- Mirror antisymmetry of the braid-closure degree-3 Vassiliev invariant:
`v₃(c*) = -v₃(c)` for every braid closure `c`. -/
theorem vassiliev3_mirror (c : Closure) :
    vassiliev3 (Markov.mirror c) = -vassiliev3 c := by
  unfold vassiliev3 vassiliev3OfJones
  rw [braidJones_mirror, moment3_invertVar]
  exact truncDivNat_neg_left (moment3 (braidJones c)) 2304

/-- Constructive braid-level chirality obstruction from `v₃(c) ≠ 0`. -/
theorem not_markov_amphichiral_of_vassiliev3_ne_zero {c : Closure}
    (hNe : vassiliev3 c ≠ 0) :
    ¬ Markov.Equivalent c (Markov.mirror c) := by
  intro hEq
  have hv := vassiliev3_markov hEq
  rw [vassiliev3_mirror] at hv
  omega0

/-- Mirror symmetry of the degree-2 Vassiliev invariant: `v₂(D^*) = v₂(D)` for every diagram. -/
theorem diagramVassiliev2_mirror (D : LinkDiagram) :
    diagramVassiliev2 D.mirror = diagramVassiliev2 D := by
  unfold diagramVassiliev2 vassiliev2OfJones
  rw [jones_mirror, moment2_invertVar]

/-- Mirror antisymmetry of the degree-3 Vassiliev invariant: `v₃(D^*) = -v₃(D)` for every
diagram (making `v₃` a general chirality detector). -/
theorem diagramVassiliev3_mirror (D : LinkDiagram) :
    diagramVassiliev3 D.mirror = -diagramVassiliev3 D := by
  unfold diagramVassiliev3 vassiliev3OfJones
  rw [jones_mirror, moment3_invertVar]
  exact truncDivNat_neg_left (moment3 (jones D)) 2304

/-- Constructive diagram-level chirality obstruction from `diagramVassiliev3 D ≠ 0`. -/
theorem not_amphichiral_of_diagramVassiliev3_ne_zero {D : LinkDiagram}
    (hNe : diagramVassiliev3 D ≠ 0) :
    ¬ Diagram.Reidemeister.Equivalent D D.mirror := by
  intro hEq
  have hv := diagramVassiliev3_reidemeister hEq
  rw [diagramVassiliev3_mirror] at hv
  omega0

/-! ## Four independent constructive definitions of the Arf invariant -/

/-- Check bit `k` of a natural bitmask `mask`. -/
@[expose] def bitAt (mask k : Nat) : Bool :=
  (mask / (2 ^ k)) % 2 = 1

/-- Build the `m × m` mod-2 Seifert matrix `V (mod 2)` as a boolean table. -/
@[expose] def seifertMod2Matrix (c : Closure) : List (List Bool) :=
  let cs := seifertCycles c
  cs.map (fun r => cs.map (fun col => decide (Int.emod (seifertEntry r col) 2 ≠ 0)))

/-- Evaluate `∑_j x_j · row[j] (mod 2)` for row `row` and bitmask `mask`. -/
@[expose] def rowDotMod2 (mask : Nat) : Nat → List Bool → Bool
  | _, [] => false
  | j, b :: rest =>
      let cur := b && bitAt mask j
      xor cur (rowDotMod2 mask (j + 1) rest)

/-- Evaluate the mod-2 Seifert quadratic form `q(x) = xᵀ V x (mod 2)` on bitmask `mask`. -/
@[expose] def evalSeifertQuadAux (mask : Nat) : Nat → List (List Bool) → Bool
  | _, [] => false
  | i, row :: rest =>
      let cur := if bitAt mask i then rowDotMod2 mask 0 row else false
      xor cur (evalSeifertQuadAux mask (i + 1) rest)

/-- Count `(zeros, ones)` of `q(x) = xᵀ V x (mod 2)` over bitmasks `0 .. rem - 1`. -/
@[expose] def countQuadAux (mat : List (List Bool)) : Nat → Nat × Nat
  | 0 => (0, 0)
  | rem + 1 =>
      let (z, o) := countQuadAux mat rem
      if evalSeifertQuadAux rem 0 mat then (z, o + 1) else (z + 1, o)

/-- Exact Brown–Arf quadratic-form counts `(zeros, ones)` over all `2^{b₁}` vectors in
`𝔽₂^{b₁}` for the canonical braid Seifert surface of `c`. -/
@[expose] def seifertArfCounts (c : Closure) : Nat × Nat :=
  let mat := seifertMod2Matrix c
  countQuadAux mat (2 ^ mat.length)

private theorem countQuadAux_sum (mat : List (List Bool)) :
    ∀ n : Nat, (countQuadAux mat n).1 + (countQuadAux mat n).2 = n
  | 0 => rfl
  | n + 1 => by
      have ih := countQuadAux_sum mat n
      change (if evalSeifertQuadAux n 0 mat then
          ((countQuadAux mat n).1, (countQuadAux mat n).2 + 1)
        else
          ((countQuadAux mat n).1 + 1, (countQuadAux mat n).2)).1 +
        (if evalSeifertQuadAux n 0 mat then
          ((countQuadAux mat n).1, (countQuadAux mat n).2 + 1)
        else
          ((countQuadAux mat n).1 + 1, (countQuadAux mat n).2)).2 = n + 1
      cases evalSeifertQuadAux n 0 mat with
      | true => rw [ite_eq_left rfl]; dsimp only; omega0
      | false => rw [ite_eq_right (by decide : false ≠ true)]; dsimp only; omega0

/-- The Brown–Arf counts sum to `2^{b₁(S(c))}` identically. -/
theorem seifertArfCounts_sum (c : Closure) :
    (seifertArfCounts c).1 + (seifertArfCounts c).2 = 2 ^ (seifertMod2Matrix c).length :=
  countQuadAux_sum (seifertMod2Matrix c) (2 ^ (seifertMod2Matrix c).length)

/-- **Arf invariant (1/4 — Brown–Arf Seifert quadratic form)**: `true` (`Arf = 1`) iff strictly
more than half of `x ∈ 𝔽₂^{b₁}` satisfy `xᵀ V x ≡ 1 [mod 2]`. -/
@[expose] def seifertArf (c : Closure) : Bool :=
  let (z, o) := seifertArfCounts c
  decide (z < o)

/-- **Arf invariant (2/4 — Robertello–Conway)**: `c₂(∇_c) mod 2`. -/
@[expose] def conwayArf (c : Closure) : Bool :=
  decide (Int.emod (Integer.coeff (conwayPoly c) 2) 2 ≠ 0)

/-- **Arf invariant (3/4 — Levine determinant congruence)**: `true` iff `det(c) ≡ ±3 [mod 8]`. -/
@[expose] def detArf (c : Closure) : Bool :=
  let r := knotDet c % 8
  decide (r = 3 ∨ r = 5)

/-- **Arf invariant (4/4 — Markov-invariant Vassiliev `v₂ mod 2`)**: `true` iff `v₂(c)` is odd. -/
@[expose] def vassilievArf (c : Closure) : Bool :=
  decide (Int.emod (vassiliev2 c) 2 ≠ 0)

/-- Artin invariance of `conwayArf`. -/
theorem conwayArf_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂) :
    conwayArf ⟨n, w₁⟩ = conwayArf ⟨n, w₂⟩ := by
  unfold conwayArf
  rw [conwayPoly_artin hEq]

/-- Full Markov invariance of `conwayArf`. -/
theorem conwayArf_markov {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    conwayArf c₁ = conwayArf c₂ := by
  unfold conwayArf
  rw [conwayPoly_markov hEq]

/-- Artin invariance of `detArf`. -/
theorem detArf_artin {n : Nat} {w₁ w₂ : Word n} (hEq : Artin.Equivalent w₁ w₂) :
    detArf ⟨n, w₁⟩ = detArf ⟨n, w₂⟩ := by
  unfold detArf
  rw [knotDet_artin hEq]

/-- Full Markov invariance of `detArf`. -/
theorem detArf_markov {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    detArf c₁ = detArf c₂ := by
  unfold detArf
  rw [knotDet_markov hEq]

/-- Full Markov invariance of `vassilievArf`. -/
theorem vassilievArf_markov {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    vassilievArf c₁ = vassilievArf c₂ := by
  unfold vassilievArf
  rw [vassiliev2_markov hEq]

/-- Mirror invariance of `vassilievArf`: `Arf(c*) = Arf(c)`. -/
theorem vassilievArf_mirror (c : Closure) :
    vassilievArf (Markov.mirror c) = vassilievArf c := by
  unfold vassilievArf
  rw [vassiliev2_mirror]

/-! ## Laurent span and Kauffman–Murasugi crossing-number lower bound -/

/-- Span of the Markov-invariant Jones polynomial `braidJones c` (in `A`, where `t = A⁻⁴`). -/
@[expose] def jonesSpan (c : Closure) : Nat :=
  Integer.span (braidJones c)

/-- Span of the diagram-level Jones polynomial `jones D`. -/
@[expose] def diagramJonesSpan (D : LinkDiagram) : Nat :=
  Integer.span (jones D)

/-- Kauffman–Murasugi–Thistlethwaite crossing-number lower bound `⌈span_A(V_K) / 4⌉`
(exact on all reduced alternating knots and links by the First Tait Conjecture). -/
@[expose] def crossingLowerBound (c : Closure) : Nat :=
  (jonesSpan c + 3) / 4

/-- Full Markov invariance of `jonesSpan`. -/
theorem jonesSpan_markov {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    jonesSpan c₁ = jonesSpan c₂ := by
  unfold jonesSpan
  rw [braidJones_markov hEq]

/-- Mirror invariance of `jonesSpan`: `span(V_{c*}) = span(V_c)`. -/
theorem jonesSpan_mirror (c : Closure) :
    jonesSpan (Markov.mirror c) = jonesSpan c := by
  unfold jonesSpan
  rw [braidJones_mirror, Integer.span_invertVar]

/-- Full Markov invariance of `crossingLowerBound`. -/
theorem crossingLowerBound_markov {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    crossingLowerBound c₁ = crossingLowerBound c₂ := by
  unfold crossingLowerBound
  rw [jonesSpan_markov hEq]

/-- Mirror invariance of `crossingLowerBound`: mirror images have equal span bounds. -/
theorem crossingLowerBound_mirror (c : Closure) :
    crossingLowerBound (Markov.mirror c) = crossingLowerBound c := by
  unfold crossingLowerBound
  rw [jonesSpan_mirror]

/-- Full Reidemeister I/II/III invariance of `diagramJonesSpan`. -/
theorem diagramJonesSpan_reidemeister {D₁ D₂ : LinkDiagram}
    (hEq : Diagram.Reidemeister.Equivalent D₁ D₂) :
    diagramJonesSpan D₁ = diagramJonesSpan D₂ := by
  unfold diagramJonesSpan
  rw [jones_equivalent hEq]

/-- Mirror invariance of `diagramJonesSpan`: `span(V_{D*}) = span(V_D)`. -/
theorem diagramJonesSpan_mirror (D : LinkDiagram) :
    diagramJonesSpan D.mirror = diagramJonesSpan D := by
  unfold diagramJonesSpan
  rw [jones_mirror, Integer.span_invertVar]

end

end Purelib.Topology.Knot.Invariants.ArfAndVassiliev
