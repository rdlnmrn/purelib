module

public import Purelib.LinearAlgebra.Symplectic.FrameEmbedding
public import Purelib.LinearAlgebra.Matrix.NormalForm.Compute
public import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Bordered
public import Purelib.LinearAlgebra.Symplectic.GraphChart
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Stability
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Comparison
import Purelib.LinearAlgebra.Matrix.Rectangular.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.LinearAlgebra.Matrix.Rectangular.Identity
import Purelib.LinearAlgebra.Matrix.Hermitian.QuadraticForm.Reality
import Purelib.Data.Gaussian.Field
import Purelib.Algebra.Ring.Normalization
import Purelib.Tactic.Ring

/-! The Kashiwara–Wall form on triples of frame vectors whose ambient sum vanishes. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Maslov

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical conj conj_add conj_conj)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Symplectic

namespace Kashiwara

/-- The three frame embeddings side by side represent addition in the ambient symplectic space. -/
@[expose] def sumMatrix {n : Nat} (a b c : LagrangianFrame n) : Rectangular Canonical (n + n) (n + (n + n)) :=
  Rectangular.hstack a.embedding (Rectangular.hstack b.embedding c.embedding)

private def firstMap {n : Nat} (a : LagrangianFrame n) : Rectangular Canonical (n + n) (n + (n + n)) :=
  Rectangular.hstack a.embedding (Rectangular.ofFn fun _ _ => 0)

private def secondMap {n : Nat} (b : LagrangianFrame n) : Rectangular Canonical (n + n) (n + (n + n)) :=
  Rectangular.hstack (Rectangular.ofFn fun _ _ => 0) (Rectangular.hstack b.embedding (Rectangular.ofFn fun _ _ => 0))

/-- Twice the Hermitian part of `ω(a u₁,b v₂)` on triples of frame coefficients. -/
def ambientForm {n : Nat} (a b : LagrangianFrame n) : SquareMatrix Canonical (n + (n + n)) :=
  let pairing := symplecticPairMatrix (firstMap a) (secondMap b)
  SquareMatrix.add pairing (adjoint pairing)

/-- Hermitian symmetry of the polarized ambient pairing. -/
theorem ambientForm_hermitian {n : Nat} (a b : LagrangianFrame n) : IsHermitian (ambientForm a b) := by
  intro i j
  unfold ambientForm
  dsimp only
  rw [SquareMatrix.add_apply, SquareMatrix.add_apply, adjoint_apply, adjoint_apply,
    conj_add, conj_conj, add_comm]

/-- Twice the Hermitian Wall form in the free coordinates of the retained triple-sum kernel. -/
def form {n : Nat} (a b c : LagrangianFrame n) (normal : NormalForm (sumMatrix a b c)) :
    SquareMatrix Canonical (n + (n + n) - normal.rank) := pullback (ambientForm a b) normal.kernelBasis

/-- The polarized form is Hermitian on all the free kernel coordinates, including its radical. -/
theorem form_hermitian {n : Nat} (a b c : LagrangianFrame n) (normal : NormalForm (sumMatrix a b c)) :
    IsHermitian (form a b c normal) := pullback_hermitian (ambientForm_hermitian a b) _

/-- A simultaneous symplectic change of frames postcomposes the triple-sum constraint. -/
theorem sumMatrix_apply {n : Nat} (S : SymplecticBlock n) (a b c : LagrangianFrame n) :
    sumMatrix (a.applySymplectic S) (b.applySymplectic S) (c.applySymplectic S) = Rectangular.mul S.toMatrix
      (sumMatrix a b c) := by
  unfold sumMatrix
  rw [Rectangular.mul_hstack, Rectangular.mul_hstack, a.embedding_applySymplectic, b.embedding_applySymplectic,
    c.embedding_applySymplectic]

/-- A simultaneous symplectic transformation preserves the ambient polarized pairing. -/
theorem ambientForm_apply {n : Nat} (S : SymplecticBlock n) (a b : LagrangianFrame n) :
    ambientForm (a.applySymplectic S) (b.applySymplectic S) = ambientForm a b := by
  have first : firstMap (a.applySymplectic S) = Rectangular.mul S.toMatrix (firstMap a) := by
    unfold firstMap
    rw [Rectangular.mul_hstack, Rectangular.mul_zeros, a.embedding_applySymplectic]
  have second : secondMap (b.applySymplectic S) = Rectangular.mul S.toMatrix (secondMap b) := by
    unfold secondMap
    rw [Rectangular.mul_hstack, Rectangular.mul_hstack, Rectangular.mul_zeros,
      b.embedding_applySymplectic]
  unfold ambientForm
  rw [first, second, symplecticPairMatrix_apply]

private abbrev Coeff (n : Nat) := Vec Canonical (n + (n + n))

private def firstIndex {n : Nat} (i : Fin n) : Fin (n + (n + n)) := Fin.castAdd (n + n) i
private def secondIndex {n : Nat} (i : Fin n) : Fin (n + (n + n)) := Fin.natAdd n (Fin.castAdd n i)
private def thirdIndex {n : Nat} (i : Fin n) : Fin (n + (n + n)) := Fin.natAdd n (Fin.natAdd n i)

private def component {n : Nat} (u : Coeff n) (read : Fin n → Fin (n + (n + n))) : Vec Canonical n :=
  Data.Vector.Basic.vectorOfFn (fun i => u (read i))

private def reorder {n : Nat} (first second third : Fin n → Fin (n + (n + n))) :
    SquareMatrix Canonical (n + (n + n)) := Rectangular.vstack (Rectangular.reindex first)
      (Rectangular.vstack (Rectangular.reindex second) (Rectangular.reindex third))

private theorem reorder_components {n : Nat} (x y z : Fin n → Fin (n + (n + n))) (u : Coeff n) :
    let v := Rectangular.apply (reorder x y z) u
    component v firstIndex = component u x ∧ component v secondIndex = component u y ∧
      component v thirdIndex = component u z := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> apply Data.Vector.Basic.vector_ext <;> intro i <;>
    dsimp only [component, firstIndex, secondIndex, thirdIndex, reorder] <;>
    rw [Data.Vector.Basic.vectorOfFn_apply, Data.Vector.Basic.vectorOfFn_apply]
  · rw [Rectangular.vstack_apply_left, Rectangular.reindex_apply]
  · rw [Rectangular.vstack_apply_right, Rectangular.vstack_apply_left, Rectangular.reindex_apply]
  · rw [Rectangular.vstack_apply_right, Rectangular.vstack_apply_right, Rectangular.reindex_apply]

private theorem tail_components {n : Nat} (u : Coeff n) :
    let tail := Data.Vector.Basic.vectorOfFn fun k : Fin (n + n) => u (Fin.natAdd n k)
    (Data.Vector.Basic.vectorOfFn fun k : Fin n => tail (Fin.castAdd n k)) = component u secondIndex ∧
      (Data.Vector.Basic.vectorOfFn fun k : Fin n => tail (Fin.natAdd n k)) = component u thirdIndex := by
  constructor <;> apply Data.Vector.Basic.vector_ext <;> intro i <;> dsimp only [component, secondIndex, thirdIndex] <;>
    rw [Data.Vector.Basic.vectorOfFn_apply, Data.Vector.Basic.vectorOfFn_apply, Data.Vector.Basic.vectorOfFn_apply]

private theorem sum_read {n : Nat} (a b c : LagrangianFrame n) (u : Coeff n) (i : Fin (n + n)) :
    (sumMatrix a b c).apply u i = a.embedding.apply (component u firstIndex) i +
      (b.embedding.apply (component u secondIndex) i + c.embedding.apply (component u thirdIndex) i) := by
  rw [sumMatrix, Rectangular.hstack_apply, Rectangular.hstack_apply, (tail_components u).1, (tail_components u).2]
  rfl

private theorem first_read {n : Nat} (a : LagrangianFrame n) (u : Coeff n) :
    (firstMap a).apply u = a.embedding.apply (component u firstIndex) := by
  apply Data.Vector.Basic.vector_ext; intro i
  rw [firstMap, Rectangular.hstack_apply, Rectangular.zeros_apply, add_zero]
  rfl

private theorem second_read {n : Nat} (b : LagrangianFrame n) (u : Coeff n) :
    (secondMap b).apply u = b.embedding.apply (component u secondIndex) := by
  apply Data.Vector.Basic.vector_ext; intro i
  rw [secondMap, Rectangular.hstack_apply, Rectangular.hstack_apply, Rectangular.zeros_apply, Rectangular.zeros_apply,
    zero_add, add_zero, (tail_components u).1]

/-- On a coefficient triple the polarized numerator pairs the first two ambient frame vectors. -/
private theorem ambient_read {n : Nat} (a b : LagrangianFrame n) (u : Coeff n) :
    let pair := symplecticPair (a.embedding.apply (component u firstIndex))
      (b.embedding.apply (component u secondIndex))
    quadraticForm (ambientForm a b) u = pair + conj pair := by
  unfold ambientForm
  dsimp only
  rw [quadraticForm_add_mat, quadraticForm_adjoint, symplecticPairMatrix_read, first_read, second_read]

private theorem swap_kernel {n : Nat} (a b c : LagrangianFrame n) (u : Coeff n)
    (ker : (sumMatrix a b c).apply u = Data.Vector.Basic.vectorOfFn (fun _ => 0)) :
    (sumMatrix b a c).apply (Rectangular.apply (reorder secondIndex firstIndex thirdIndex) u) =
      Data.Vector.Basic.vectorOfFn (fun _ => 0) := by
  obtain ⟨hx, hy, hz⟩ := reorder_components secondIndex firstIndex thirdIndex u
  apply Data.Vector.Basic.vector_ext
  intro i
  have zero := congrArg (fun v : Vec Canonical (n + n) => v i) ker
  rw [sum_read] at zero
  rw [sum_read, hx, hy, hz, add_left_comm]
  exact zero

private theorem swap_read {n : Nat} (a b : LagrangianFrame n) (u : Coeff n) :
    quadraticForm (ambientForm a b) u = -quadraticForm (ambientForm b a)
      (Rectangular.apply (reorder secondIndex firstIndex thirdIndex) u) := by
  obtain ⟨hx, hy, _⟩ := reorder_components secondIndex firstIndex thirdIndex u
  rw [ambient_read, ambient_read]
  have conjNeg (z : Canonical) : conj (-z) = -conj z := by
    apply Purelib.Data.Gaussian.Basic.ext <;> rfl
  rw [hx, hy, symplecticPair_swap (a.embedding.apply _) (b.embedding.apply _),
    conjNeg, conj_conj]
  ring1

private theorem cyclic_kernel {n : Nat} (a b c : LagrangianFrame n) (u : Coeff n)
    (ker : (sumMatrix a b c).apply u = Data.Vector.Basic.vectorOfFn (fun _ => 0)) :
    (sumMatrix b c a).apply (Rectangular.apply (reorder secondIndex thirdIndex firstIndex) u) =
      Data.Vector.Basic.vectorOfFn (fun _ => 0) := by
  obtain ⟨hx, hy, hz⟩ := reorder_components secondIndex thirdIndex firstIndex u
  apply Data.Vector.Basic.vector_ext
  intro i
  have zero := congrArg (fun v : Vec Canonical (n + n) => v i) ker
  rw [sum_read] at zero
  rw [sum_read, hx, hy, hz, ← add_assoc, add_comm _ (a.embedding.apply _ i)]
  exact zero

/-- Along a zero-sum triple the three cyclic pairings have the same Hermitian part. -/
private theorem cyclic_read {n : Nat} (a b c : LagrangianFrame n) (u : Coeff n)
    (ker : (sumMatrix a b c).apply u = Data.Vector.Basic.vectorOfFn (fun _ => 0)) :
    quadraticForm (ambientForm a b) u = quadraticForm (ambientForm b c)
      (Rectangular.apply (reorder secondIndex thirdIndex firstIndex) u) := by
  let x := a.embedding.apply (component u firstIndex)
  let y := b.embedding.apply (component u secondIndex)
  let z := c.embedding.apply (component u thirdIndex)
  let yz := Data.Vector.Basic.vectorOfFn fun i => y i + z i
  have sum : (Data.Vector.Basic.vectorOfFn fun i => x i + yz i) = Data.Vector.Basic.vectorOfFn (fun _ => 0) := by
    apply Data.Vector.Basic.vector_ext
    intro i
    have zero := congrArg (fun v : Vec Canonical (n + n) => v i) ker
    rw [sum_read] at zero
    rw [Data.Vector.Basic.vectorOfFn_apply, show yz i = y i + z i from Data.Vector.Basic.vectorOfFn_apply _ i]
    exact zero
  have constraint := congrArg (symplecticPair y) sum
  rw [symplecticPair_add, symplecticPair_zero] at constraint
  dsimp only [yz] at constraint
  rw [symplecticPair_add, b.embedding_isotropic, zero_add, symplecticPair_swap x y] at constraint
  have eq : symplecticPair y z = conj (symplecticPair x y) := by
    calc
      _ = conj (symplecticPair x y) +
          (-conj (symplecticPair x y) + symplecticPair y z) := by ring1
      _ = _ := by rw [constraint, add_zero]
  obtain ⟨hx, hy, _⟩ := reorder_components secondIndex thirdIndex firstIndex u
  rw [ambient_read, ambient_read]
  rw [hx, hy]
  change symplecticPair x y + _ = symplecticPair y z + _
  rw [eq, conj_conj, add_comm]

end Kashiwara

/-- Signature of the Hermitian Wall form on the actual kernel of the three frame embeddings. -/
def kashiwaraIndex {n : Nat} (a b c : LagrangianFrame n) : Int :=
  let normal := NormalForm.compute (Kashiwara.sumMatrix a b c)
  kernelSignature normal (Kashiwara.ambientForm a b) (Kashiwara.ambientForm_hermitian a b)

/-- The integer is the signature of the explicit Wall form in the computed free kernel coordinates. -/
theorem kashiwaraIndex_eq_signature {n : Nat} (a b c : LagrangianFrame n) :
    let normal := NormalForm.compute (Kashiwara.sumMatrix a b c)
    kashiwaraIndex a b c = signature (Kashiwara.form a b c normal) (Kashiwara.form_hermitian a b c normal) := by
  rfl

/-- Every ambient symplectic transformation preserves the Wall signature, also for nontransverse triples. -/
theorem kashiwaraIndex_symplectic {n : Nat} (S : SymplecticBlock n) (a b c : LagrangianFrame n) :
    kashiwaraIndex (a.applySymplectic S) (b.applySymplectic S) (c.applySymplectic S) = kashiwaraIndex a b c := by
  have eqSignature {m r s : Nat} {C : Rectangular Canonical r m} {D : Rectangular Canonical s m}
      (first : NormalForm C) (second : NormalForm D) {A B : SquareMatrix Canonical m} (eq : A = B)
      (hA : IsHermitian A) (hB : IsHermitian B) (ker : ∀ v, C.apply v = Data.Vector.Basic.vectorOfFn (fun _ => 0) ↔
        D.apply v = Data.Vector.Basic.vectorOfFn (fun _ => 0)) :
      kernelSignature first A hA = kernelSignature second B hB := by
    cases eq
    exact kernelSignature_eq_of_kernel_iff first second A hA ker
  unfold kashiwaraIndex
  apply eqSignature _ _ (Kashiwara.ambientForm_apply S a b) (Kashiwara.ambientForm_hermitian _ _)
    (Kashiwara.ambientForm_hermitian _ _)
  intro v
  rw [Kashiwara.sumMatrix_apply, Rectangular.apply_mul]
  constructor
  · intro zero
    have recover := congrArg (Rectangular.apply S.sympInvMatrix) zero
    rw [← Rectangular.apply_mul, Rectangular.apply_zero] at recover
    have inverse : Rectangular.mul S.sympInvMatrix S.toMatrix = Multiplication.scaleIdentity 1 :=
      S.sympInvMatrix_mul.trans scaleIdentity_one_eq_identity.symm
    rw [inverse, Rectangular.apply_unit] at recover
    exact recover
  · intro zero
    rw [zero, Rectangular.apply_zero]

/-- Exchanging the first two Lagrangians reverses the Wall signature in every dimension. -/
theorem kashiwaraIndex_swap_12 {n : Nat} (a b c : LagrangianFrame n) :
    kashiwaraIndex b a c = -kashiwaraIndex a b c := by
  unfold kashiwaraIndex
  let swap := Kashiwara.reorder (n := n) Kashiwara.secondIndex Kashiwara.firstIndex Kashiwara.thirdIndex
  exact kernelSignature_neg_of_maps _ _ (Kashiwara.ambientForm_hermitian b a) (Kashiwara.ambientForm_hermitian a b)
    swap swap (Kashiwara.swap_kernel b a c) (Kashiwara.swap_kernel a b c)
    (fun v _ => Kashiwara.swap_read b a v) (fun v _ => Kashiwara.swap_read a b v)

/-- Moving the first Lagrangian to the end preserves the Wall signature, including singular triples. -/
theorem kashiwaraIndex_cyclic {n : Nat} (a b c : LagrangianFrame n) : kashiwaraIndex a b c = kashiwaraIndex b c a := by
  unfold kashiwaraIndex
  let cycle := Kashiwara.reorder (n := n) Kashiwara.secondIndex Kashiwara.thirdIndex Kashiwara.firstIndex
  refine kernelSignature_eq_of_maps _ _ (Kashiwara.ambientForm_hermitian a b) (Kashiwara.ambientForm_hermitian b c)
    cycle (Rectangular.mul cycle cycle) (Kashiwara.cyclic_kernel a b c) ?_ (Kashiwara.cyclic_read a b c) ?_
  · intro w zero
    rw [Rectangular.apply_mul]
    exact Kashiwara.cyclic_kernel c a b _ (Kashiwara.cyclic_kernel b c a w zero)
  · intro w zero
    rw [Rectangular.apply_mul]
    exact (Kashiwara.cyclic_read b c a w zero).trans
      (Kashiwara.cyclic_read c a b _ (Kashiwara.cyclic_kernel b c a w zero))

/-- Exchanging the final two Lagrangians negates the Wall signature. -/
theorem kashiwaraIndex_swap_23 {n : Nat} (a b c : LagrangianFrame n) : kashiwaraIndex a c b = -kashiwaraIndex a b c :=
  (kashiwaraIndex_cyclic a c b).trans ((kashiwaraIndex_swap_12 b c a).trans
    (congrArg Neg.neg (kashiwaraIndex_cyclic a b c).symm))

/-- Exchanging the outer two Lagrangians negates the Wall signature. -/
theorem kashiwaraIndex_swap_13 {n : Nat} (a b c : LagrangianFrame n) : kashiwaraIndex c b a = -kashiwaraIndex a b c :=
  (kashiwaraIndex_cyclic c b a).trans (kashiwaraIndex_swap_12 a b c)

/-- Repeating the first two Lagrangians produces zero Wall signature. -/
theorem kashiwaraIndex_self_left {n : Nat} (a b : LagrangianFrame n) : kashiwaraIndex a a b = 0 := by
  have h := kashiwaraIndex_swap_12 a a b
  omega0

/-- Repeating the outer two Lagrangians produces zero Wall signature. -/
theorem kashiwaraIndex_self_mid {n : Nat} (a b : LagrangianFrame n) : kashiwaraIndex a b a = 0 := by
  have h := kashiwaraIndex_swap_13 a b a
  omega0

/-- Repeating the final two Lagrangians produces zero Wall signature. -/
theorem kashiwaraIndex_self_right {n : Nat} (a b : LagrangianFrame n) : kashiwaraIndex a b b = 0 := by
  have h := kashiwaraIndex_swap_23 a b b
  omega0

namespace Kashiwara

open Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext vector_eq_at)
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open LagrangianFrame (GraphCoordinates)

variable {n : Nat} {s : Data.Rat.Fraction.Rational} {a b c : LagrangianFrame n}

private abbrev sheared (F : LagrangianFrame n) (s : Data.Rat.Fraction.Rational) :=
  F.applySymplectic (LagrangianFrame.graphShear n s)

private abbrev horizontal (F : LagrangianFrame n) (s : Data.Rat.Fraction.Rational) (u : Vec Canonical n) :=
  Rectangular.apply (F.shearHorizontal s) u

private theorem embedded {F : LagrangianFrame n} (g : GraphCoordinates F s) (u : Vec Canonical n) (i : Fin n) :
    (sheared F s).embedding.apply u (Fin.castAdd n i) = horizontal F s u i ∧
    (sheared F s).embedding.apply u (Fin.natAdd n i) = Rectangular.apply g.operator (horizontal F s u) i := by
  constructor
  · rw [LagrangianFrame.embedding, Rectangular.vstack_apply_left, (F.graphShear_blocks s).1]
  · rw [LagrangianFrame.embedding, Rectangular.vstack_apply_right, (F.graphShear_blocks s).2, g.vertical_action]

private theorem chart_kernel (ga : GraphCoordinates a s) (gb : GraphCoordinates b s) (gc : GraphCoordinates c s)
    (v : Coeff n) :
    let x := horizontal a s (component v firstIndex)
    let y := horizontal b s (component v secondIndex)
    let z := horizontal c s (component v thirdIndex)
    (sumMatrix (sheared a s) (sheared b s) (sheared c s)).apply v = vectorOfFn (fun _ => 0) ↔
      (∀ i, x i + (y i + z i) = 0) ∧
      (∀ i, Rectangular.apply ga.operator x i + (Rectangular.apply gb.operator y i +
        Rectangular.apply gc.operator z i) = 0) := by
  intro x y z
  have left (i : Fin n) : (sumMatrix (sheared a s) (sheared b s) (sheared c s)).apply v (Fin.castAdd n i) =
        x i + (y i + z i) := by
    rw [sum_read, (embedded ga _ _).1, (embedded gb _ _).1, (embedded gc _ _).1]
  have right (i : Fin n) : (sumMatrix (sheared a s) (sheared b s) (sheared c s)).apply v (Fin.natAdd n i) =
      Rectangular.apply ga.operator x i + (Rectangular.apply gb.operator y i + Rectangular.apply gc.operator z i) := by
    rw [sum_read, (embedded ga _ _).2, (embedded gb _ _).2, (embedded gc _ _).2]
  constructor
  · intro ker
    exact ⟨fun i => (left i).symm.trans ((vector_eq_at ker _).trans (vectorOfFn_apply _ _)),
      fun i => (right i).symm.trans ((vector_eq_at ker _).trans (vectorOfFn_apply _ _))⟩
  · intro eq
    apply vector_ext
    intro i
    rcases Data.Fin.addCases_split i with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [left, eq.1 i, vectorOfFn_apply]
    · rw [right, eq.2 i, vectorOfFn_apply]

private abbrev firstCoord (F : LagrangianFrame n) (s : Data.Rat.Fraction.Rational)
    (read : Fin n → Fin (n + (n + n))) :=
  Rectangular.mul (F.shearHorizontal s) (Rectangular.reindex read)

private theorem firstCoord_apply (F : LagrangianFrame n) (s : Data.Rat.Fraction.Rational)
    (read : Fin n → Fin (n + (n + n))) (v : Coeff n) :
    (firstCoord F s read).apply v = horizontal F s (component v read) := by
  rw [firstCoord, Rectangular.apply_mul]
  apply congrArg (Rectangular.apply (F.shearHorizontal s))
  apply vector_ext; intro i; rw [Rectangular.reindex_apply, component, vectorOfFn_apply]

private abbrev toPair (a b : LagrangianFrame n) (s : Data.Rat.Fraction.Rational) :=
  Rectangular.vstack (firstCoord a s firstIndex) (Rectangular.neg (firstCoord b s secondIndex))

private theorem pair_components (v : Coeff n) (i : Fin n) :
    (toPair a b s).apply v (Fin.castAdd n i) = horizontal a s (component v firstIndex) i ∧
    (toPair a b s).apply v (Fin.natAdd n i) = -(horizontal b s (component v secondIndex) i) := by
  constructor
  · rw [toPair, Rectangular.vstack_apply_left, firstCoord_apply]
  · rw [toPair, Rectangular.vstack_apply_right, Rectangular.neg_apply, vectorOfFn_apply, firstCoord_apply]

private theorem chart_pair (ga : GraphCoordinates a s) (gb : GraphCoordinates b s) (gc : GraphCoordinates c s)
    (v : Coeff n) (ker : (sumMatrix (sheared a s) (sheared b s) (sheared c s)).apply v = vectorOfFn (fun _ => 0)) :
    let A := difference ga.operator gc.operator
    let B := difference gb.operator gc.operator
    let w := (toPair a b s).apply v
    (DiagonalRestriction.constraint A B).apply w = vectorOfFn (fun _ => 0) ∧
      quadraticForm (ambientForm (sheared a s) (sheared b s)) v =
        quadraticForm (Arithmetic.scale (⟨2, 0⟩ : Canonical) (DiagonalRestriction.form A B)) w := by
  intro A B w
  let x := horizontal a s (component v firstIndex)
  let y := horizontal b s (component v secondIndex)
  let z := horizontal c s (component v thirdIndex)
  let y' := vectorOfFn fun i => -y i
  have hx (i : Fin n) : w (Fin.castAdd n i) = x i := (pair_components v i).1
  have hy (i : Fin n) : w (Fin.natAdd n i) = y' i :=
    (pair_components v i).2.trans (vectorOfFn_apply (fun j => -y j) i).symm
  obtain ⟨sum, vert⟩ := (chart_kernel ga gb gc v).1 ker
  have matched := (DiagonalRestriction.graph_equations ga.operator gb.operator gc.operator x y z sum).1 vert
  constructor
  · apply vector_ext
    intro i
    rw [DiagonalRestriction.constraint_at A B w x y' hx hy, vectorOfFn_apply]
    have eq : Rectangular.apply A x i = Rectangular.apply B y' i := vector_eq_at matched i
    rw [eq, sub_self]
  · let pair := symplecticPair ((sheared a s).embedding.apply (component v firstIndex))
        ((sheared b s).embedding.apply (component v secondIndex))
    have components : pair = Vector.Dot.dot (conjugateVector (Rectangular.apply ga.operator x)) y -
          Vector.Dot.dot (conjugateVector x) (Rectangular.apply gb.operator y) := by
      dsimp only [pair]
      rw [symplecticPair_components]
      unfold Vector.Dot.dot
      congr 1 <;> apply sumFin_congr <;> intro i <;> rw [conjugateVector_apply]
      · rw [(embedded ga _ _).2, (embedded gb _ _).1]
      · rw [(embedded ga _ _).1, (embedded gb _ _).2]
    have pairEq : pair = quadraticForm (DiagonalRestriction.form A B) w :=
      components.trans ((DiagonalRestriction.graph_pair_of_zero_sum ga.operator gb.hermitian gc.hermitian x y z
        sum vert).trans (DiagonalRestriction.quadratic_read A B w x y' hx hy).symm)
    have hForm := DiagonalRestriction.hermitian (difference_hermitian ga.hermitian gc.hermitian)
      (difference_hermitian gb.hermitian gc.hermitian)
    have fixed : conj (quadraticForm (DiagonalRestriction.form A B) w) =
        quadraticForm (DiagonalRestriction.form A B) w := by
      rw [← quadraticForm_adjoint, (isHermitian_iff_adjoint _).1 hForm]
    rw [ambient_read, quadraticForm_scale]
    change pair + conj pair = _
    rw [pairEq, fixed, show (⟨2, 0⟩ : Canonical) = 2 by decide +kernel]
    ring1

private abbrev pairLeft (n : Nat) : Rectangular Canonical n (n + n) := Rectangular.reindex (Fin.castAdd n)
private abbrev pairRight (n : Nat) : Rectangular Canonical n (n + n) := Rectangular.reindex (Fin.natAdd n)

private abbrev fromPair (ga : GraphCoordinates a s) (gb : GraphCoordinates b s) (gc : GraphCoordinates c s) :=
  Rectangular.vstack (Rectangular.mul ga.inverse.inverse (pairLeft n))
    (Rectangular.vstack (Rectangular.mul gb.inverse.inverse (Rectangular.neg (pairRight n)))
      (Rectangular.mul gc.inverse.inverse (Rectangular.add (pairRight n) (Rectangular.neg (pairLeft n)))))

private theorem chart_section (ga : GraphCoordinates a s) (gb : GraphCoordinates b s) (gc : GraphCoordinates c s)
    (w : Vec Canonical (n + n)) :
    let v := (fromPair ga gb gc).apply w
    let A := difference ga.operator gc.operator
    let B := difference gb.operator gc.operator
    (toPair a b s).apply v = w ∧ ((DiagonalRestriction.constraint A B).apply w = vectorOfFn (fun _ => 0) →
      (sumMatrix (sheared a s) (sheared b s) (sheared c s)).apply v = vectorOfFn (fun _ => 0)) := by
  intro v A B
  let x := (pairLeft n).apply w
  let y := (pairRight n).apply w
  let negY := vectorOfFn fun i => -y i
  let tail := vectorOfFn fun i => y i + -x i
  have readFirst : component v firstIndex = Rectangular.apply ga.inverse.inverse x := by
    apply vector_ext
    intro i
    dsimp only [component, firstIndex, v, fromPair]
    rw [vectorOfFn_apply, Rectangular.vstack_apply_left, Rectangular.apply_mul]
  have readSecond : component v secondIndex = Rectangular.apply gb.inverse.inverse negY := by
    apply vector_ext
    intro i
    dsimp only [component, secondIndex, v, fromPair]
    rw [vectorOfFn_apply, Rectangular.vstack_apply_right, Rectangular.vstack_apply_left,
      Rectangular.apply_mul, Rectangular.neg_apply]
  have readThird : component v thirdIndex = Rectangular.apply gc.inverse.inverse tail := by
    apply vector_ext
    intro i
    dsimp only [component, thirdIndex, v, fromPair]
    rw [vectorOfFn_apply, Rectangular.vstack_apply_right, Rectangular.vstack_apply_right,
      Rectangular.apply_mul, Rectangular.add_apply, Rectangular.neg_apply]
    apply congrArg (fun t => Rectangular.apply gc.inverse.inverse t i)
    apply vector_ext; intro j; dsimp only [tail]; rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
  have hx : horizontal a s (component v firstIndex) = x := by
    rw [readFirst]; exact ga.horizontal_lift x
  have hy : horizontal b s (component v secondIndex) = negY := by
    rw [readSecond]; exact gb.horizontal_lift negY
  have hz : horizontal c s (component v thirdIndex) = tail := by
    rw [readThird]; exact gc.horizontal_lift tail
  have twice : (vectorOfFn fun i => -negY i) = y := by
    apply vector_ext; intro i; dsimp only [negY]; rw [vectorOfFn_apply, vectorOfFn_apply, neg_neg]
  constructor
  · apply vector_ext
    intro i
    rcases Data.Fin.addCases_split i with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [(pair_components v i).1, hx]
      exact Rectangular.reindex_apply _ _ _
    · rw [(pair_components v i).2, hy]
      exact ((vectorOfFn_apply _ _).symm.trans (vector_eq_at twice i)).trans (Rectangular.reindex_apply _ _ _)
  · intro ker
    apply (chart_kernel ga gb gc v).2
    rw [hx, hy, hz]
    have sum (i : Fin n) : x i + (negY i + tail i) = 0 := by
      dsimp only [negY, tail]
      rw [vectorOfFn_apply, vectorOfFn_apply]
      ring1
    refine ⟨sum, (DiagonalRestriction.graph_equations ga.operator gb.operator gc.operator x negY tail sum).2 ?_⟩
    rw [twice]
    apply vector_ext
    intro i
    have e := vector_eq_at ker i
    rw [DiagonalRestriction.constraint_at A B w x y (fun j => (Rectangular.reindex_apply _ _ _).symm)
      (fun j => (Rectangular.reindex_apply _ _ _).symm), vectorOfFn_apply] at e
    calc
      _ = (Rectangular.apply A x i - Rectangular.apply B y i) + Rectangular.apply B y i := by ring1
      _ = _ := by rw [e, zero_add]

end Kashiwara

/-- In a common graph chart the Wall index is the alternating sum of three ordinary Hermitian signatures.

The chart can contain coincident or intersecting graphs. The signature identity uses the full
kernel of their difference constraint and retains every zero direction. -/
theorem kashiwaraIndex_graphChart {n : Nat} {s : Data.Rat.Fraction.Rational} {a b c : LagrangianFrame n}
    (ga : LagrangianFrame.GraphCoordinates a s) (gb : LagrangianFrame.GraphCoordinates b s)
    (gc : LagrangianFrame.GraphCoordinates c s) :
    kashiwaraIndex a b c =
      signature (difference ga.operator gc.operator) (difference_hermitian ga.hermitian gc.hermitian)
      - signature (difference gb.operator gc.operator) (difference_hermitian gb.hermitian gc.hermitian)
      - signature (difference ga.operator gb.operator) (difference_hermitian ga.hermitian gb.hermitian) := by
  let A := difference ga.operator gc.operator
  let B := difference gb.operator gc.operator
  let hA := difference_hermitian ga.hermitian gc.hermitian
  let hB := difference_hermitian gb.hermitian gc.hermitian
  let hShape := DiagonalRestriction.hermitian hA hB
  let W := Kashiwara.ambientForm (Kashiwara.sheared a s) (Kashiwara.sheared b s)
  let hW := Kashiwara.ambientForm_hermitian (Kashiwara.sheared a s) (Kashiwara.sheared b s)
  let first := NormalForm.compute (Kashiwara.sumMatrix (Kashiwara.sheared a s)
    (Kashiwara.sheared b s) (Kashiwara.sheared c s))
  let second := NormalForm.compute (DiagonalRestriction.constraint A B)
  let T := Kashiwara.toPair a b s
  let U := Kashiwara.fromPair ga gb gc
  let hScaled := isHermitian_scale_real hShape 2
  have eq := kernelSignature_eq_of_maps first second hW hScaled T U
    (fun v ker => (Kashiwara.chart_pair ga gb gc v ker).1) (fun w ker => (Kashiwara.chart_section ga gb gc w).2 ker)
    (fun v ker => (Kashiwara.chart_pair ga gb gc v ker).2) (fun w ker => by
      obtain ⟨sectionEq, back⟩ := Kashiwara.chart_section ga gb gc w
      have read := (Kashiwara.chart_pair ga gb gc (U.apply w) (back ker)).2
      rw [sectionEq] at read
      exact read.symm)
  rw [← kashiwaraIndex_symplectic (LagrangianFrame.graphShear n s) a b c]
  change kernelSignature first W hW = _
  rw [eq, kernelSignature_scale_pos second hShape (by decide : (0 : Data.Rat.Fraction.Rational) < 2) hScaled,
    DiagonalRestriction.kernelSignature_eq hA hB second]
  have same : difference A B = difference ga.operator gb.operator := difference_cancel_right _ _ _
  have sigEq {M N : SquareMatrix Canonical n} (eq : M = N) (hM : IsHermitian M) (hN : IsHermitian N) :
      signature M hM = signature N hN := by cases eq; rfl
  rw [sigEq same _ (difference_hermitian ga.hermitian gb.hermitian)]

/-- The four-frame Kashiwara–Wall cocycle, including nontransverse triples in every finite dimension. -/
theorem kashiwaraIndex_cocycle {n : Nat} (a b c d : LagrangianFrame n) :
    kashiwaraIndex a b c - kashiwaraIndex a b d + kashiwaraIndex a c d - kashiwaraIndex b c d = 0 := by
  let chart := LagrangianFrame.commonGraphChart [a, b, c, d]
  let ga := a.graphCoordinates chart.val (chart.property a (.head _))
  let gb := b.graphCoordinates chart.val (chart.property b (.tail _ (.head _)))
  let gc := c.graphCoordinates chart.val (chart.property c (.tail _ (.tail _ (.head _))))
  let gd := d.graphCoordinates chart.val (chart.property d (.tail _ (.tail _ (.tail _ (.head _)))))
  rw [kashiwaraIndex_graphChart ga gb gc, kashiwaraIndex_graphChart ga gb gd,
    kashiwaraIndex_graphChart ga gc gd, kashiwaraIndex_graphChart gb gc gd]
  omega0

/-- Reparametrizing the last frame of a Wall triple leaves the index unchanged. -/
theorem kashiwaraIndex_rightMul {n : Nat} (a b c d : LagrangianFrame n) (R : SquareMatrix Canonical n)
    (hx : d.x = Multiplication.mul c.x R) (hy : d.y = Multiplication.mul c.y R) :
    kashiwaraIndex a b d = kashiwaraIndex a b c := by
  let chart := LagrangianFrame.commonGraphChart [a, b, c, d]
  let ga := a.graphCoordinates chart.val (chart.property a (.head _))
  let gb := b.graphCoordinates chart.val (chart.property b (.tail _ (.head _)))
  let gc := c.graphCoordinates chart.val (chart.property c (.tail _ (.tail _ (.head _))))
  let gd := d.graphCoordinates chart.val (chart.property d (.tail _ (.tail _ (.tail _ (.head _)))))
  have equal := gc.operator_eq_of_rightMul gd R hx hy
  have read {X Y Z : SquareMatrix Canonical n} (hX : IsHermitian X) (hY : IsHermitian Y) (hZ : IsHermitian Z)
      (same : Y = Z) : signature (difference X Y) (difference_hermitian hX hY) =
        signature (difference X Z) (difference_hermitian hX hZ) := by cases same; rfl
  rw [kashiwaraIndex_graphChart ga gb gd, kashiwaraIndex_graphChart ga gb gc,
    read ga.hermitian gd.hermitian gc.hermitian equal, read gb.hermitian gd.hermitian gc.hermitian equal]

/-- Reparametrizing the first frame of a Wall triple leaves the index unchanged. -/
theorem kashiwaraIndex_rightMul_first {n : Nat} (a a' b c : LagrangianFrame n) (R : SquareMatrix Canonical n)
    (hx : a'.x = Multiplication.mul a.x R) (hy : a'.y = Multiplication.mul a.y R) :
    kashiwaraIndex a' b c = kashiwaraIndex a b c :=
  (kashiwaraIndex_cyclic a' b c).trans
    ((kashiwaraIndex_rightMul b c a a' R hx hy).trans (kashiwaraIndex_cyclic a b c).symm)

/-- Reparametrizing the middle frame of a Wall triple leaves the index unchanged. -/
theorem kashiwaraIndex_rightMul_second {n : Nat} (a b b' c : LagrangianFrame n) (R : SquareMatrix Canonical n)
    (hx : b'.x = Multiplication.mul b.x R) (hy : b'.y = Multiplication.mul b.y R) :
    kashiwaraIndex a b' c = kashiwaraIndex a b c :=
  (kashiwaraIndex_cyclic c a b').symm.trans
    ((kashiwaraIndex_rightMul c a b b' R hx hy).trans (kashiwaraIndex_cyclic c a b))

namespace Kashiwara

open Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext vector_eq_at)
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_zero)
open Multiplication (identity)

private theorem axis_read {n : Nat} (u : Vec Canonical n) (i : Fin n) :
    (LagrangianFrame.vertical n).embedding.apply u (Fin.castAdd n i) = 0 ∧
    (LagrangianFrame.vertical n).embedding.apply u (Fin.natAdd n i) = u i ∧
    (LagrangianFrame.horizontal n).embedding.apply u (Fin.castAdd n i) = u i ∧
    (LagrangianFrame.horizontal n).embedding.apply u (Fin.natAdd n i) = 0 := by
  have idAction : Rectangular.apply identity u = u := by rw [← scaleIdentity_one_eq_identity, Rectangular.apply_unit]
  have zeroAction : Rectangular.apply (matrixOfFn fun _ _ => (0 : Canonical)) u i = 0 := by
    rw [Rectangular.apply_at]
    exact (sumFin_congr (right := fun _ => 0) (fun j => by rw [matrixOfFn_apply, zero_mul])).trans sumFin_zero
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold LagrangianFrame.embedding
  · rw [Rectangular.vstack_apply_left]; exact zeroAction
  · rw [Rectangular.vstack_apply_right]; exact vector_eq_at idAction i
  · rw [Rectangular.vstack_apply_left]; exact vector_eq_at idAction i
  · rw [Rectangular.vstack_apply_right]; exact zeroAction

private theorem axis_constraint {n : Nat} (F : LagrangianFrame n) (v : Coeff n) :
    let x := component v firstIndex
    let y := component v secondIndex
    let z := component v thirdIndex
    (sumMatrix (LagrangianFrame.vertical n) (LagrangianFrame.horizontal n) F).apply v = vectorOfFn (fun _ => 0) ↔
      (∀ i, x i = -Rectangular.apply F.y z i) ∧ (∀ i, y i = -Rectangular.apply F.x z i) := by
  intro x y z
  have left (i : Fin n) : (sumMatrix (LagrangianFrame.vertical n) (LagrangianFrame.horizontal n) F).apply v
      (Fin.castAdd n i) = y i + Rectangular.apply F.x z i := by
    rw [sum_read, (axis_read _ i).1, (axis_read _ i).2.2.1, zero_add, LagrangianFrame.embedding,
      Rectangular.vstack_apply_left]
  have right (i : Fin n) : (sumMatrix (LagrangianFrame.vertical n) (LagrangianFrame.horizontal n) F).apply v
      (Fin.natAdd n i) = x i + Rectangular.apply F.y z i := by
    rw [sum_read, (axis_read _ i).2.1, (axis_read _ i).2.2.2, zero_add, LagrangianFrame.embedding,
      Rectangular.vstack_apply_right]
  have move (a b : Canonical) (h : a + b = 0) : a = -b := by
    calc a = (a + b) - b := by ring1
         _ = -b := by rw [h]; ring1
  constructor
  · intro ker
    exact ⟨fun i => move _ _ ((right i).symm.trans ((vector_eq_at ker _).trans (vectorOfFn_apply _ _))),
      fun i => move _ _ ((left i).symm.trans ((vector_eq_at ker _).trans (vectorOfFn_apply _ _)))⟩
  · intro eq
    apply vector_ext; intro i
    rcases Data.Fin.addCases_split i with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [left, eq.2 i, vectorOfFn_apply]; ring1
    · rw [right, eq.1 i, vectorOfFn_apply]; ring1

private theorem axis_quadratic {n : Nat} (F : LagrangianFrame n) (v : Coeff n)
    (ker : (sumMatrix (LagrangianFrame.vertical n) (LagrangianFrame.horizontal n) F).apply v =
      vectorOfFn (fun _ => 0)) :
    let Q := Multiplication.mul (adjoint F.y) F.x
    let z := component v thirdIndex
    quadraticForm (ambientForm (LagrangianFrame.vertical n) (LagrangianFrame.horizontal n)) v =
      quadraticForm (Arithmetic.scale (⟨2, 0⟩ : Canonical) Q) z := by
  intro Q z
  let first := (LagrangianFrame.vertical n).embedding.apply (component v firstIndex)
  let second := (LagrangianFrame.horizontal n).embedding.apply (component v secondIndex)
  have eq := (axis_constraint F v).1 ker
  have pair : symplecticPair first second = quadraticForm Q z := by
    rw [symplecticPair_components, quadraticForm, matrixVector_eq_rectangular]
    change _ = Vector.Dot.dot (conjugateVector z) (Rectangular.apply (Rectangular.mul (adjoint F.y) F.x) z)
    rw [Rectangular.apply_mul, ← Rectangular.adjoint_square, ← Rectangular.inner_apply]
    unfold Vector.Dot.dot
    have vanishes : Purelib.Algebra.FiniteSum.Fin.sumFin
        (fun i : Fin n => conj (first (Fin.castAdd n i)) * second (Fin.natAdd n i)) = 0 :=
      (sumFin_congr (right := fun _ => 0) (fun i => by
        dsimp only [first]; rw [(axis_read _ i).1, Purelib.Data.Gaussian.Basic.conj_zero, zero_mul])).trans sumFin_zero
    rw [vanishes, Purelib.Algebra.Ring.Normalization.sub_zero]
    apply sumFin_congr
    intro i
    dsimp only [first, second]
    rw [(axis_read _ i).2.1, (axis_read _ i).2.2.1, eq.1 i, eq.2 i, conjugateVector_apply]
    have negConj (a : Canonical) : conj (-a) = -conj a := by apply Purelib.Data.Gaussian.Basic.ext <;> rfl
    rw [negConj]
    ring1
  have hQ : IsHermitian Q := (isHermitian_iff_adjoint _).2 (by
    dsimp only [Q]; rw [adjoint_mul, adjoint_adjoint]; exact F.isotropic)
  have real : conj (quadraticForm Q z) = quadraticForm Q z := by
    rw [← quadraticForm_adjoint, (isHermitian_iff_adjoint _).1 hQ]
  rw [ambient_read, quadraticForm_scale]
  change symplecticPair first second + conj (symplecticPair first second) = _
  rw [pair, real, show (⟨2, 0⟩ : Canonical) = 2 by decide +kernel]
  ring1

end Kashiwara

/-- The crossing form `Y* X` of any certified Lagrangian frame is Hermitian by isotropy. -/
theorem frameCrossingForm_hermitian {n : Nat} (F : LagrangianFrame n) :
    IsHermitian (Multiplication.mul (adjoint F.y) F.x) :=
  (isHermitian_iff_adjoint _).2 (by rw [adjoint_mul, adjoint_adjoint]; exact F.isotropic)

/-- Relative to the vertical and horizontal axes, the Wall signature is the signature of `Y* X`.

This identity holds for every certified frame, including intersections with either coordinate axis. -/
theorem kashiwaraIndex_vertical_horizontal {n : Nat} (F : LagrangianFrame n) :
    kashiwaraIndex (LagrangianFrame.vertical n) (LagrangianFrame.horizontal n) F =
      signature (Multiplication.mul (adjoint F.y) F.x) (frameCrossingForm_hermitian F) := by
  let Q := Multiplication.mul (adjoint F.y) F.x
  let hQ := frameCrossingForm_hermitian F
  let V := LagrangianFrame.vertical n
  let H := LagrangianFrame.horizontal n
  let c := NormalForm.compute (Kashiwara.sumMatrix V H F)
  let T := Rectangular.reindex (K := Canonical) (Kashiwara.thirdIndex (n := n))
  let U := Rectangular.vstack (Rectangular.neg F.y)
    (Rectangular.vstack (Rectangular.neg F.x) (Multiplication.scaleIdentity (n := n) (1 : Canonical)))
  have read (v : Kashiwara.Coeff n) : T.apply v = Kashiwara.component v Kashiwara.thirdIndex := by
    apply Data.Vector.Basic.vector_ext; intro i
    rw [Rectangular.reindex_apply, Kashiwara.component, Data.Vector.Basic.vectorOfFn_apply]
  have right (w : Vec Canonical n) : Kashiwara.component (U.apply w) Kashiwara.thirdIndex = w := by
    apply Data.Vector.Basic.vector_ext; intro i
    dsimp only [Kashiwara.component, Kashiwara.thirdIndex, U]
    rw [Data.Vector.Basic.vectorOfFn_apply, Rectangular.vstack_apply_right, Rectangular.vstack_apply_right,
      Rectangular.apply_unit]
  have maps (w : Vec Canonical n) : (Kashiwara.sumMatrix V H F).apply (U.apply w) =
      Data.Vector.Basic.vectorOfFn (fun _ => 0) := by
    apply (Kashiwara.axis_constraint F _).2
    rw [right]
    constructor <;> intro i
    · dsimp only [Kashiwara.component, Kashiwara.firstIndex, U]
      rw [Data.Vector.Basic.vectorOfFn_apply, Rectangular.vstack_apply_left, Rectangular.neg_apply,
        Data.Vector.Basic.vectorOfFn_apply]
    · dsimp only [Kashiwara.component, Kashiwara.secondIndex, U]
      rw [Data.Vector.Basic.vectorOfFn_apply, Rectangular.vstack_apply_right, Rectangular.vstack_apply_left,
        Rectangular.neg_apply, Data.Vector.Basic.vectorOfFn_apply]
  have scaled := isHermitian_scale_real hQ 2
  change kernelSignature c (Kashiwara.ambientForm V H) (Kashiwara.ambientForm_hermitian V H) = _
  apply (kernelSignature_eq_of_parametrization c (Kashiwara.ambientForm_hermitian V H) scaled T U maps
    (fun v ker => by rw [read]; exact Kashiwara.axis_quadratic F v ker)
    (fun w => by rw [Kashiwara.axis_quadratic F _ (maps w), right])).trans
  exact signature_scale_pos hQ (by decide : (0 : Data.Rat.Fraction.Rational) < 2) scaled

end Purelib.LinearAlgebra.SpectralFlow.Maslov
