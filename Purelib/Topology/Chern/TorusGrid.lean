module

public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Periodic discrete torus grids and link configurations

Defines finite periodic `M × N` torus grids (`Grid`), exact cyclic index
arithmetic, `Fin`-indexed integer sums with cyclic-shift and transposition
identities, and nonzero Gaussian-rational link configurations (`LinkConfig`)
supporting vertex gauge transformations, orientation reversal, edgewise
perturbations, and single-row/column mesh subdivision.
-/

namespace Purelib.Topology.Chern.TorusGrid

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Field (mul_ne_zero_direct)

public section

/-! ## Finite integer sums over `Fin n` -/

/-- Structural finite integer sum `∑_{i : Fin n} f i`. -/
@[expose] def finSumInt : ∀ {n : Nat}, (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + finSumInt (fun j => f j.succ)

/-- Pointwise congruence for `finSumInt`. -/
theorem finSumInt_congr : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i : Fin n, f i = g i) → finSumInt f = finSumInt g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
      change f 0 + finSumInt (fun j => f j.succ) = g 0 + finSumInt (fun j => g j.succ)
      rw [h 0, finSumInt_congr (fun j => h j.succ)]

/-- Zero sum vanishes. -/
theorem finSumInt_zero : ∀ {n : Nat}, finSumInt (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | _ + 1 => by
      change (0 : Int) + finSumInt (fun _ => (0 : Int)) = 0
      rw [finSumInt_zero]; ring0

/-- Additivity of `finSumInt`. -/
theorem finSumInt_add : ∀ {n : Nat} (f g : Fin n → Int),
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
      change (f 0 + g 0) + finSumInt (fun j => f j.succ + g j.succ) =
        (f 0 + finSumInt (fun j => f j.succ)) + (g 0 + finSumInt (fun j => g j.succ))
      rw [finSumInt_add (fun j => f j.succ) (fun j => g j.succ)]
      ring0

/-- Subtraction of `finSumInt`. -/
theorem finSumInt_sub : ∀ {n : Nat} (f g : Fin n → Int),
    finSumInt (fun i => f i - g i) = finSumInt f - finSumInt g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
      change (f 0 - g 0) + finSumInt (fun j => f j.succ - g j.succ) =
        (f 0 + finSumInt (fun j => f j.succ)) - (g 0 + finSumInt (fun j => g j.succ))
      rw [finSumInt_sub (fun j => f j.succ) (fun j => g j.succ)]
      ring0

/-- Negation of `finSumInt`. -/
theorem finSumInt_neg : ∀ {n : Nat} (f : Fin n → Int),
    finSumInt (fun i => -f i) = -finSumInt f
  | 0, _ => rfl
  | _ + 1, f => by
      change -f 0 + finSumInt (fun j => -f j.succ) = -(f 0 + finSumInt (fun j => f j.succ))
      rw [finSumInt_neg (fun j => f j.succ)]
      ring0

/-- Splitting off the last term of `finSumInt` on `Fin (n + 1)`. -/
theorem finSumInt_snoc : ∀ {n : Nat} (f : Fin (n + 1) → Int),
    finSumInt f = finSumInt (fun i : Fin n => f i.castSucc) + f (Fin.last n)
  | 0, f => by
      change f 0 + 0 = 0 + f (Fin.last 0)
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [h0]; ring0
  | n + 1, f => by
      change f 0 + finSumInt (fun j : Fin (n + 1) => f j.succ) =
        (f 0 + finSumInt (fun j : Fin n => f j.succ.castSucc)) + f (Fin.last (n + 1))
      rw [finSumInt_snoc (fun j : Fin (n + 1) => f j.succ)]
      have h1 : ∀ j : Fin n, j.castSucc.succ = j.succ.castSucc := fun j => Fin.ext rfl
      have h2 : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
      rw [finSumInt_congr (fun j => congrArg f (h1 j)), h2]
      ring0

/-- Cyclic forward shift on `Fin n` (`n > 0`). -/
@[expose] def finNext {n : Nat} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

/-- Cyclic shift invariance of `finSumInt`. -/
theorem finSumInt_shift {n : Nat} (hn : 0 < n) (f : Fin n → Int) :
    finSumInt (fun i : Fin n => f (finNext hn i)) = finSumInt f := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ m =>
      rw [finSumInt_snoc (fun i : Fin (m + 1) => f (finNext hn i))]
      have hcast : ∀ i : Fin m, finNext hn i.castSucc = i.succ := fun i => by
        apply Fin.ext
        change (i.val + 1) % (m + 1) = i.val + 1
        exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
      have hlast : finNext hn (Fin.last m) = (0 : Fin (m + 1)) := by
        apply Fin.ext
        change (m + 1) % (m + 1) = 0
        exact Nat.mod_self (m + 1)
      rw [finSumInt_congr (fun i => congrArg f (hcast i)), hlast]
      change finSumInt (fun i : Fin m => f i.succ) + f 0 =
        f 0 + finSumInt (fun i : Fin m => f i.succ)
      ring0

/-- Fubini swap for double `finSumInt`. -/
theorem finSumInt_comm : ∀ {m n : Nat} (f : Fin m → Fin n → Int),
    finSumInt (fun i => finSumInt (fun j => f i j)) =
      finSumInt (fun j => finSumInt (fun i => f i j))
  | 0, _, _ => by
      change (0 : Int) = finSumInt (fun _ => (0 : Int))
      rw [finSumInt_zero]
  | _ + 1, _, f => by
      change finSumInt (fun j => f 0 j) +
          finSumInt (fun i => finSumInt (fun j => f i.succ j)) =
        finSumInt (fun j => f 0 j + finSumInt (fun i => f i.succ j))
      rw [finSumInt_comm (fun i j => f i.succ j),
        finSumInt_add (fun j => f 0 j) (fun j => finSumInt (fun i => f i.succ j))]

/-! ## Periodic `M × N` torus grids and link configurations -/

set_option genInjectivity false in
/-- A finite periodic `nx × ny` torus grid (`nx > 0`, `ny > 0`). -/
structure Grid where
  /-- Number of horizontal vertices/plaquettes. -/ nx : Nat
  /-- Number of vertical vertices/plaquettes. -/ ny : Nat
  /-- Positivity of horizontal size. -/ hx : 0 < nx
  /-- Positivity of vertical size. -/ hy : 0 < ny

constructive_injectivity Grid

namespace Grid

/-- Next horizontal vertex index (wrapping modulo `nx`). -/
@[expose] def nextX (g : Grid) (i : Fin g.nx) : Fin g.nx := finNext g.hx i

/-- Next vertical vertex index (wrapping modulo `ny`). -/
@[expose] def nextY (g : Grid) (j : Fin g.ny) : Fin g.ny := finNext g.hy j

/-- Transpose grid swapping `x` and `y` axes (reversing torus orientation). -/
@[expose] def transpose (g : Grid) : Grid where
  nx := g.ny
  ny := g.nx
  hx := g.hy
  hy := g.hx

/-- Grid obtained by inserting one extra horizontal row (`ny → ny + 1`). -/
@[expose] def splitY (g : Grid) : Grid where
  nx := g.nx
  ny := g.ny + 1
  hx := g.hx
  hy := Nat.zero_lt_succ g.ny

/-- Grid obtained by inserting one extra vertical column (`nx → nx + 1`). -/
@[expose] def splitX (g : Grid) : Grid where
  nx := g.nx + 1
  ny := g.ny
  hx := Nat.zero_lt_succ g.nx
  hy := g.hy

/-- Sum an integer function over all vertices/plaquettes of a torus grid. -/
@[expose] def gridSumInt (g : Grid) (f : Fin g.nx → Fin g.ny → Int) : Int :=
  finSumInt (fun i => finSumInt (fun j => f i j))

/-- Pointwise congruence for `gridSumInt`. -/
theorem gridSumInt_congr (g : Grid) {f₁ f₂ : Fin g.nx → Fin g.ny → Int}
    (h : ∀ i j, f₁ i j = f₂ i j) :
    g.gridSumInt f₁ = g.gridSumInt f₂ :=
  finSumInt_congr (fun i => finSumInt_congr (fun j => h i j))

/-- Additivity of `gridSumInt`. -/
theorem gridSumInt_add (g : Grid) (f₁ f₂ : Fin g.nx → Fin g.ny → Int) :
    g.gridSumInt (fun i j => f₁ i j + f₂ i j) = g.gridSumInt f₁ + g.gridSumInt f₂ := by
  unfold gridSumInt
  rw [finSumInt_congr (fun i => finSumInt_add (f₁ i) (f₂ i)), finSumInt_add]

/-- Subtraction of `gridSumInt`. -/
theorem gridSumInt_sub (g : Grid) (f₁ f₂ : Fin g.nx → Fin g.ny → Int) :
    g.gridSumInt (fun i j => f₁ i j - f₂ i j) = g.gridSumInt f₁ - g.gridSumInt f₂ := by
  unfold gridSumInt
  rw [finSumInt_congr (fun i => finSumInt_sub (f₁ i) (f₂ i)), finSumInt_sub]

/-- Horizontal cyclic shift invariance of `gridSumInt`. -/
theorem gridSumInt_shiftX (g : Grid) (f : Fin g.nx → Fin g.ny → Int) :
    g.gridSumInt (fun i j => f (g.nextX i) j) = g.gridSumInt f :=
  finSumInt_shift g.hx (fun i => finSumInt (fun j => f i j))

/-- Vertical cyclic shift invariance of `gridSumInt`. -/
theorem gridSumInt_shiftY (g : Grid) (f : Fin g.nx → Fin g.ny → Int) :
    g.gridSumInt (fun i j => f i (g.nextY j)) = g.gridSumInt f :=
  finSumInt_congr (fun i => finSumInt_shift g.hy (fun j => f i j))

/-- Transposition invariance of `gridSumInt`. -/
theorem gridSumInt_transpose (g : Grid) (f : Fin g.nx → Fin g.ny → Int) :
    g.transpose.gridSumInt (fun j i => f i j) = g.gridSumInt f :=
  (finSumInt_comm f).symm

end Grid

set_option genInjectivity false in
/-- Nonzero Gaussian-rational link assignment on the directed edges of a periodic torus grid:
- `linkX i j`: edge `(i, j) → (nextX i, j)`
- `linkY i j`: edge `(i, j) → (i, nextY j)`
Reverse edges carry the conjugate links automatically (`u_{ē} = conj u_e`). -/
structure LinkConfig (g : Grid) where
  /-- Horizontal link `(i, j) → (i + 1, j)`. -/ linkX : Fin g.nx → Fin g.ny → Canonical
  /-- Vertical link `(i, j) → (i, j + 1)`. -/ linkY : Fin g.nx → Fin g.ny → Canonical
  /-- Every horizontal link is nonzero. -/ linkX_ne_zero : ∀ i j, linkX i j ≠ 0
  /-- Every vertical link is nonzero. -/ linkY_ne_zero : ∀ i j, linkY i j ≠ 0

constructive_injectivity LinkConfig

namespace LinkConfig

/-- Oriented CCW plaquette holonomy `h_□(i, j) = u_X(i,j) * u_Y(i+1,j) * conj(u_X(i,j+1)) * conj(u_Y(i,j))`. -/
@[expose] def holonomy {g : Grid} (cfg : LinkConfig g)
    (i : Fin g.nx) (j : Fin g.ny) : Canonical :=
  cfg.linkX i j * cfg.linkY (g.nextX i) j *
    Canonical.conj (cfg.linkX i (g.nextY j)) * Canonical.conj (cfg.linkY i j)

/-- Every plaquette holonomy is nonzero. -/
theorem holonomy_ne_zero {g : Grid} (cfg : LinkConfig g)
    (i : Fin g.nx) (j : Fin g.ny) : cfg.holonomy i j ≠ 0 :=
  mul_ne_zero_direct
    (mul_ne_zero_direct
      (mul_ne_zero_direct (cfg.linkX_ne_zero i j) (cfg.linkY_ne_zero (g.nextX i) j))
      (Canonical.conj_ne_zero (cfg.linkX_ne_zero i (g.nextY j))))
    (Canonical.conj_ne_zero (cfg.linkY_ne_zero i j))

/-- Vertex gauge transformation `u'_{p → q} = conj λ_p * u_{p → q} * λ_q` for an arbitrary
(not necessarily unit-norm) nonzero rational gauge field `lam`. -/
@[expose] def gaugeTransform {g : Grid} (cfg : LinkConfig g)
    (lam : Fin g.nx → Fin g.ny → Canonical) (hlam : ∀ i j, lam i j ≠ 0) :
    LinkConfig g where
  linkX i j := Canonical.conj (lam i j) * cfg.linkX i j * lam (g.nextX i) j
  linkY i j := Canonical.conj (lam i j) * cfg.linkY i j * lam i (g.nextY j)
  linkX_ne_zero i j :=
    mul_ne_zero_direct (mul_ne_zero_direct (Canonical.conj_ne_zero (hlam i j)) (cfg.linkX_ne_zero i j))
      (hlam (g.nextX i) j)
  linkY_ne_zero i j :=
    mul_ne_zero_direct (mul_ne_zero_direct (Canonical.conj_ne_zero (hlam i j)) (cfg.linkY_ne_zero i j))
      (hlam i (g.nextY j))

/-- Edgewise multiplicative perturbation `u'_e = u_e * δ_e`. -/
@[expose] def perturb {g : Grid} (cfg : LinkConfig g)
    (dX dY : Fin g.nx → Fin g.ny → Canonical)
    (hdX : ∀ i j, dX i j ≠ 0) (hdY : ∀ i j, dY i j ≠ 0) :
    LinkConfig g where
  linkX i j := cfg.linkX i j * dX i j
  linkY i j := cfg.linkY i j * dY i j
  linkX_ne_zero i j := mul_ne_zero_direct (cfg.linkX_ne_zero i j) (hdX i j)
  linkY_ne_zero i j := mul_ne_zero_direct (cfg.linkY_ne_zero i j) (hdY i j)

/-- Transpose a link configuration by swapping `x` and `y` axes (reversing torus orientation). -/
@[expose] def transpose {g : Grid} (cfg : LinkConfig g) :
    LinkConfig g.transpose where
  linkX j i := cfg.linkY i j
  linkY j i := cfg.linkX i j
  linkX_ne_zero j i := cfg.linkY_ne_zero i j
  linkY_ne_zero j i := cfg.linkX_ne_zero i j

/-- Cyclic horizontal shift by one column (`i ↦ g.nextX i`). -/
@[expose] def shiftX {g : Grid} (cfg : LinkConfig g) : LinkConfig g where
  linkX i j := cfg.linkX (g.nextX i) j
  linkY i j := cfg.linkY (g.nextX i) j
  linkX_ne_zero i j := cfg.linkX_ne_zero (g.nextX i) j
  linkY_ne_zero i j := cfg.linkY_ne_zero (g.nextX i) j

/-- Cyclic vertical shift by one row (`j ↦ g.nextY j`). -/
@[expose] def shiftY {g : Grid} (cfg : LinkConfig g) : LinkConfig g where
  linkX i j := cfg.linkX i (g.nextY j)
  linkY i j := cfg.linkY i (g.nextY j)
  linkX_ne_zero i j := cfg.linkX_ne_zero i (g.nextY j)
  linkY_ne_zero i j := cfg.linkY_ne_zero i (g.nextY j)

/-- Edgewise product of two link configurations on the same torus grid. -/
@[expose] def mul {g : Grid} (cfg₁ cfg₂ : LinkConfig g) : LinkConfig g :=
  cfg₁.perturb cfg₂.linkX cfg₂.linkY cfg₂.linkX_ne_zero cfg₂.linkY_ne_zero

/-- Split the last row (`j = ny - 1`, wrapping back to `0`) by inserting one intermediate
horizontal ring of links `vX` and factoring each vertical link `linkY i (ny - 1)` into
`aY i * bY i` (exact factorization). Arbitrary row splits reduce to this by cyclic shift. -/
@[expose] def splitLastRow {g : Grid} (cfg : LinkConfig g)
    (aY bY vX : Fin g.nx → Canonical)
    (haY : ∀ i, aY i ≠ 0) (hbY : ∀ i, bY i ≠ 0) (hvX : ∀ i, vX i ≠ 0) :
    LinkConfig g.splitY where
  linkX i j :=
    if h : j.val < g.ny then cfg.linkX i ⟨j.val, h⟩
    else vX i
  linkY i j :=
    if h1 : j.val + 1 < g.ny then cfg.linkY i ⟨j.val, Nat.lt_of_succ_lt h1⟩
    else if j.val + 1 = g.ny then aY i
    else bY i
  linkX_ne_zero i j := by
    by_cases h : j.val < g.ny
    · rw [dite_eq_left h]; exact cfg.linkX_ne_zero i ⟨j.val, h⟩
    · rw [dite_eq_right h]; exact hvX i
  linkY_ne_zero i j := by
    by_cases h1 : j.val + 1 < g.ny
    · rw [dite_eq_left h1]; exact cfg.linkY_ne_zero i ⟨j.val, Nat.lt_of_succ_lt h1⟩
    · rw [dite_eq_right h1]
      by_cases h2 : j.val + 1 = g.ny
      · rw [ite_eq_left h2]; exact haY i
      · rw [ite_eq_right h2]; exact hbY i

/-- Split the last column (`i = nx - 1`) via transposition + `splitLastRow` + transposition. -/
@[expose] def splitLastCol {g : Grid} (cfg : LinkConfig g)
    (aX bX vY : Fin g.ny → Canonical)
    (haX : ∀ j, aX j ≠ 0) (hbX : ∀ j, bX j ≠ 0) (hvY : ∀ j, vY j ≠ 0) :
    LinkConfig g.splitX :=
  (cfg.transpose.splitLastRow aX bX vY haX hbX hvY).transpose

end LinkConfig

end

end Purelib.Topology.Chern.TorusGrid
