module

public import Purelib.Algebra.Quaternion.SplitMatrix
public import Purelib.Geometry.Projective.Quaternion.Finite.Enumeration
public import Purelib.Geometry.Projective.Line.Finite
import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.Field.Finite.Odd.Presentation
import Purelib.Algebra.Quaternion.Projective.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.List.Append
import Purelib.Data.List.Filter
import Purelib.Data.List.Membership
public import Purelib.Data.List.Flatten
import Purelib.LinearAlgebra.Coordinates2.RankOne
import Purelib.Geometry.Rotations.FiniteField.Classification
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-!
# Finite projective matrix representatives

The original odd-field quaternion charts are transported through a retained
splitting certificate. Normalization preserves the exact input matrix class,
and the resulting list contains precisely one representative of each class.
Nonzero singular classes are the outer products of two canonical projective
line pairs, with an executable normalization from their original factors.
-/

public section

namespace Purelib.Geometry.Projective.Matrix.Finite

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Field.Finite.Odd.Presentation (FiniteOddFieldPresentation TwoSquareRepresentation)
open Purelib.Algebra.Quaternion
open Purelib.Algebra.Quaternion.Projective.Basic
open Purelib.Data.List
open Purelib.Geometry.Projective.Line (Proj)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix -> Matrix2

variable {K : Type*} [ExplicitField K] (presentation : FiniteOddFieldPresentation K)
    (split : TwoSquareRepresentation (-1 : K))

/-- Transport the original canonical non-null quaternion list to invertible matrices.

Every entry uses the same retained splitting certificate. The original
list order and original non-null proportions determine these representatives;
no matrix equality scan or quotient enumeration is performed.
-/
@[expose] def representatives : List (Matrix2.Invertible K) :=
  presentation.nonNullProjectiveRepresentatives.map (SplitMatrix.toInvertible split)

/-- Normalize an original invertible matrix using the retained quaternion charts.

The input is decoded once and its original canonicalization is retained
before matrix readback. Its explicit scale certificate identifies the
same original projective matrix class.
-/
@[expose] def normalize (value : Matrix2.Invertible K) : Matrix2.Invertible K :=
  let decoded := SplitMatrix.fromInvertible split presentation.twoNonzero value
  let normalized := presentation.canonicalize decoded
  SplitMatrix.toInvertible split normalized.representative

/-- The transported finite matrix list has no repeated matrix records. -/
theorem representatives_nodup : (representatives presentation split).Nodup :=
  Nodup.nodup_map_of_injective (fun _ _ equal =>
    SplitMatrix.toInvertible_injective split presentation.twoNonzero equal)
      presentation.nonNullProjectiveRepresentatives_nodup

/-- The computed matrix normalization belongs to the transported finite list. -/
theorem normalize_mem (value : Matrix2.Invertible K) :
    normalize presentation split value ∈ representatives presentation split :=
  Map.mem_map.mpr ⟨_, presentation.canonicalize_mem _, rfl⟩

/-- The normalized matrix retains an explicit nonzero scale from the original input matrix. -/
theorem equivalent_normalize (value : Matrix2.Invertible K) :
    value.Equivalent (normalize presentation split value) := by
  let decoded := SplitMatrix.fromInvertible split presentation.twoNonzero value
  have equivalent := (SplitMatrix.toInvertible_equivalent_iff split presentation.twoNonzero
    decoded (presentation.canonicalize decoded).representative).mpr
      (presentation.canonicalize decoded).equivalent
  rw [SplitMatrix.toInvertible_fromInvertible] at equivalent
  exact equivalent

/-- Two listed matrix representatives in the same projective class are equal.

The exact supplied scale is reflected to the original canonical quaternion
parents. Their first nonzero coordinate proves equality, and matrix readback
retains that same equality without a new normalization.
-/
theorem eq_of_equivalent {left right : Matrix2.Invertible K}
    (leftMember : left ∈ representatives presentation split)
    (rightMember : right ∈ representatives presentation split)
    (equivalent : left.Equivalent right) : left = right := by
  rcases Map.mem_map.mp leftMember with ⟨leftSource, leftSourceMember, leftEqual⟩
  rcases Map.mem_map.mp rightMember with ⟨rightSource, rightSourceMember, rightEqual⟩
  have sourceEquivalent := (SplitMatrix.toInvertible_equivalent_iff split presentation.twoNonzero
    leftSource rightSource).mp (by rw [leftEqual, rightEqual]; exact equivalent)
  have rawEqual := presentation.projective_eq_of_equivalent
    (presentation.raw_mem_of_nonNull_mem leftSourceMember)
    (presentation.raw_mem_of_nonNull_mem rightSourceMember) sourceEquivalent
  have sourceEqual : leftSource = rightSource := NonNullProportion.ext
    (congrArg Proportion.scalar rawEqual) (congrArg Proportion.vector rawEqual)
  exact leftEqual.symm.trans ((congrArg (SplitMatrix.toInvertible split) sourceEqual).trans rightEqual)

/-- The complete projective matrix representative list has order `q(q²-1)`.

The retained coordinate bijection transports the original canonical
quaternion enumeration. Its certified Euclidean rotation count supplies
the same length formula for these actual matrix representatives.
-/
theorem representatives_length :
    (representatives presentation split).length = presentation.carrier.length *
      (presentation.carrier.length * presentation.carrier.length - 1) := by
  calc
    _ = presentation.nonNullProjectiveRepresentatives.length := Map.length_map _ _
    _ = presentation.rotations.length := (Map.length_map _ _).symm
    _ = _ := presentation.rotationCarrierCount_formula_via_projectiveBijection

/-- Enumerate nonzero singular matrix classes by their two original projective-line factors.

The projective-line list is retained outside the entry-producing functions.
Each original column and row pair contributes its exact outer matrix, in
the rectangular order of the same two cached lists.
-/
@[expose] def singularRepresentatives : List (Matrix2 K) :=
  let points := Proj.finiteRepresentatives presentation
  points.flatMap fun column => points.map (Matrix2.outer column)

/-- The singular matrix representative list has exactly `(q+1)²` entries. -/
theorem singularRepresentatives_length :
    (singularRepresentatives presentation).length =
      (presentation.carrier.length + 1) * (presentation.carrier.length + 1) := by
  unfold singularRepresentatives
  rw [Flatten.flatMap_map_length, Proj.finiteRepresentatives_length]

/-- Every listed singular matrix retains a nonzero entry and determinant zero. -/
theorem singularRepresentatives_nonzero_singular {matrix : Matrix2 K}
    (member : matrix ∈ singularRepresentatives presentation) : matrix.IsNonzero ∧ matrix.determinant = 0 := by
  rcases Flatten.mem_flatMap.mp member with ⟨column, columnMember, rowMember⟩
  rcases Map.mem_map.mp rowMember with ⟨row, rowMember, equal⟩
  have columnNonzero := Proj.finiteRepresentatives_nonzero presentation columnMember
  have rowNonzero := Proj.finiteRepresentatives_nonzero presentation rowMember
  exact ⟨(congrArg Matrix2.IsNonzero equal).mp (Matrix2.outer_nonzero columnNonzero rowNonzero),
    (congrArg Matrix2.determinant equal).symm.trans (Matrix2.determinant_outer column row)⟩

/-- Canonical projective factors are determined by the nonzero scalar class of their original outer matrix. -/
private theorem canonical_factors_eq_of_scale {leftColumn leftRow rightColumn rightRow : Proj K}
    (leftColumnMember : leftColumn ∈ Proj.finiteRepresentatives presentation)
    (leftRowMember : leftRow ∈ Proj.finiteRepresentatives presentation)
    (rightColumnMember : rightColumn ∈ Proj.finiteRepresentatives presentation)
    (rightRowMember : rightRow ∈ Proj.finiteRepresentatives presentation)
    (factor : K) (nonzero : factor ≠ 0)
    (represents : Matrix2.outer rightColumn rightRow = Matrix2.scalarScale factor (Matrix2.outer leftColumn leftRow)) :
    leftColumn = rightColumn ∧ leftRow = rightRow := by
  have leftColumnNonzero := Proj.finiteRepresentatives_nonzero presentation leftColumnMember
  have leftRowNonzero := Proj.finiteRepresentatives_nonzero presentation leftRowMember
  have equal : Matrix2.outer (leftColumn.scale factor) leftRow = Matrix2.outer rightColumn rightRow :=
    (Matrix2.outer_scale_column leftColumn leftRow factor).trans represents.symm
  have columns := (Proj.equivalent_scale_left_iff leftColumn rightColumn factor nonzero).mp
    (Matrix2.outer_equal_columns leftRowNonzero equal)
  have rows := Matrix2.outer_equal_rows (Proj.scale_nonzero nonzero leftColumnNonzero) equal
  exact ⟨Proj.finiteRepresentatives_eq_of_equivalent presentation leftColumnMember rightColumnMember columns,
    Proj.finiteRepresentatives_eq_of_equivalent presentation leftRowMember rightRowMember rows⟩

/-- Listed singular matrices in the same nonzero scalar class are equal.

The original row and column factors determine their two projective labels.
Their canonical projective-line coordinates therefore agree, which recovers
the same retained outer matrix.
-/
theorem singularRepresentatives_eq_of_scale {left right : Matrix2 K}
    (leftMember : left ∈ singularRepresentatives presentation)
    (rightMember : right ∈ singularRepresentatives presentation) (factor : K) (nonzero : factor ≠ 0)
    (represents : right = Matrix2.scalarScale factor left) : left = right := by
  rcases Flatten.mem_flatMap.mp leftMember with ⟨leftColumn, leftColumnMember, leftRowMember⟩
  rcases Map.mem_map.mp leftRowMember with ⟨leftRow, leftRowMember, leftEqual⟩
  rcases Flatten.mem_flatMap.mp rightMember with ⟨rightColumn, rightColumnMember, rightRowMember⟩
  rcases Map.mem_map.mp rightRowMember with ⟨rightRow, rightRowMember, rightEqual⟩
  have factors := canonical_factors_eq_of_scale presentation leftColumnMember leftRowMember rightColumnMember
    rightRowMember factor nonzero (by rw [leftEqual, rightEqual]; exact represents)
  exact leftEqual.symm.trans ((congrArg (fun column => Matrix2.outer column leftRow) factors.1).trans
    ((congrArg (Matrix2.outer rightColumn) factors.2).trans rightEqual))

/-- The rectangular singular representative list has no duplicate matrices. -/
theorem singularRepresentatives_nodup : (singularRepresentatives presentation).Nodup := by
  let points := Proj.finiteRepresentatives presentation
  have rectangle : ∀ columns : List (Proj K), (∀ column ∈ columns, column ∈ points) → columns.Nodup →
      (columns.flatMap fun column => points.map (Matrix2.outer column)).Nodup := by
    intro columns
    induction columns with
    | nil => intro _ _; exact List.Pairwise.nil
    | cons head tail inductionHypothesis =>
        intro included nodup
        have headMember := included head List.mem_cons_self
        have headNonzero := Proj.finiteRepresentatives_nonzero presentation headMember
        apply Nodup.nodup_append
        · exact Nodup.nodup_map_of_injective (fun _ _ equal => Matrix2.outer_row_injective headNonzero equal)
            (Proj.finiteRepresentatives_nodup presentation)
        · exact inductionHypothesis (fun column member => included column (List.mem_cons_of_mem head member))
            (List.pairwise_cons.mp nodup).2
        · intro left leftMember right rightMember equal
          rcases Map.mem_map.mp leftMember with ⟨leftRow, leftRowMember, leftEqual⟩
          rcases Flatten.mem_flatMap.mp rightMember with ⟨rightColumn, rightColumnMember, rightRowMember⟩
          rcases Map.mem_map.mp rightRowMember with ⟨rightRow, rightRowMember, rightEqual⟩
          have columns := (canonical_factors_eq_of_scale presentation headMember leftRowMember
            (included rightColumn (List.mem_cons_of_mem head rightColumnMember)) rightRowMember
            1 presentation.one_ne_zero (by
              rw [leftEqual, rightEqual, Matrix2.scalarScale_one]
              exact equal.symm)).1
          exact (List.pairwise_cons.mp nodup).1 rightColumn rightColumnMember columns
  exact rectangle points (fun _ member => member) (Proj.finiteRepresentatives_nodup presentation)

/-- Compute the listed scalar class of an original nonzero singular matrix.

The original rank-one factorization is cached first. Each of its two
nonzero factors is normalized once, and the product of their retained
scales relates the listed outer matrix to the exact original input.
-/
@[expose] def singularNormalize (matrix : Matrix2 K) (nonzero : matrix.IsNonzero)
    (singular : matrix.determinant = 0) :
    Σ' factor : K, Σ' representative : Matrix2 K, factor ≠ 0 ∧
      representative ∈ singularRepresentatives presentation ∧ representative = Matrix2.scalarScale factor matrix := by
  letI : DecidableEq K := presentation.eqDecidable
  let factorization := Matrix2.rankOneFactorization matrix presentation.one_ne_zero nonzero singular
  let column := Proj.finiteNormalize presentation factorization.column factorization.columnNonzero
  let row := Proj.finiteNormalize presentation factorization.row factorization.rowNonzero
  refine ⟨column.1 * row.1, Matrix2.outer column.2.1 row.2.1,
    ExplicitField.mul_ne_zero column.2.2.1 row.2.2.1, ?_, ?_⟩
  · exact Flatten.mem_flatMap.mpr ⟨column.2.1, column.2.2.2.1,
      Map.mem_map.mpr ⟨row.2.1, row.2.2.2.1, rfl⟩⟩
  · calc
      Matrix2.outer column.2.1 row.2.1 = Matrix2.outer (factorization.column.scale column.1) row.2.1 :=
        congrArg (fun point => Matrix2.outer point row.2.1) column.2.2.2.2
      _ = Matrix2.outer (factorization.column.scale column.1) (factorization.row.scale row.1) :=
        congrArg (Matrix2.outer (factorization.column.scale column.1)) row.2.2.2.2
      _ = Matrix2.scalarScale (column.1 * row.1) (Matrix2.outer factorization.column factorization.row) :=
        Matrix2.outer_scale_both factorization.column factorization.row column.1 row.1
      _ = Matrix2.scalarScale (column.1 * row.1) matrix :=
        congrArg (Matrix2.scalarScale (column.1 * row.1)) factorization.reconstruction

end Purelib.Geometry.Projective.Matrix.Finite

namespace Purelib.Geometry.Projective.Matrix.Finite

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Field.Finite.Odd.Presentation (FiniteOddFieldPresentation)
open Purelib.Data.List
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix -> Matrix2

variable {K : Type*} [ExplicitField K] (presentation : FiniteOddFieldPresentation K)

/-- Nonzero carrier scalars retained from the presented finite field, without any splitting certificate. -/
@[expose] def nonzeroCarrier : List K :=
  letI : DecidableEq K := presentation.eqDecidable
  presentation.carrier.filter (fun x => decide (x ≠ 0))

/-- Membership in `nonzeroCarrier` is exact nonvanishing. -/
private theorem mem_nonzeroCarrier_iff {x : K} :
    x ∈ nonzeroCarrier presentation ↔ x ≠ 0 := by
  let : DecidableEq K := presentation.eqDecidable
  unfold nonzeroCarrier
  constructor
  · intro h
    exact of_decide_eq_true (Filter.mem_filter.mp h).2
  · intro hx
    exact Filter.mem_filter.mpr ⟨presentation.carrierComplete x, decide_eq_true hx⟩

omit [ExplicitField K] in
/-- Filtering a duplicate-free list to exclude an absent element is the identity. -/
private theorem filter_ne_of_not_mem [DecidableEq K] (target : K) :
    ∀ {values : List K}, target ∉ values → values.filter (fun x => decide (x ≠ target)) = values
  | [], _ => rfl
  | head :: tail, notMem => by
      have hne : head ≠ target := fun h => notMem (h ▸ List.mem_cons_self)
      have hTail : target ∉ tail := fun h => notMem (List.mem_cons_of_mem head h)
      rw [Filter.filter_cons_of_pos (predicate := fun x => decide (x ≠ target)) (decide_eq_true hne)]
      exact congrArg (List.cons head) (filter_ne_of_not_mem target hTail)

omit [ExplicitField K] in
/-- Removing a single element from a duplicate-free list decreases its length by one. -/
private theorem length_filter_ne_succ [DecidableEq K] (target : K) :
    ∀ {values : List K}, values.Nodup → target ∈ values →
      (values.filter (fun x => decide (x ≠ target))).length + 1 = values.length
  | [], _, mem => nomatch mem
  | head :: tail, nodup, mem => by
      rcases List.pairwise_cons.mp nodup with ⟨headNotInTail, tailNodup⟩
      by_cases hEq : head = target
      · rw [Filter.filter_cons_of_neg (predicate := fun x => decide (x ≠ target))
          (by rw [hEq]; intro h; exact of_decide_eq_true h rfl)]
        have notInTail : target ∉ tail := fun h => headNotInTail target h hEq
        rw [filter_ne_of_not_mem target notInTail]
        rfl
      · have memTail : target ∈ tail := by
          rcases Membership.mem_cons.mp mem with hHead | hTail
          · exact False.elim (hEq hHead.symm)
          · exact hTail
        rw [Filter.filter_cons_of_pos (predicate := fun x => decide (x ≠ target)) (decide_eq_true hEq)]
        change ((tail.filter (fun x => decide (x ≠ target))).length + 1) + 1 = tail.length + 1
        exact congrArg (· + 1) (length_filter_ne_succ target tailNodup memTail)

/-- The nonzero scalar list has length `q - 1`. -/
private theorem nonzeroCarrier_length :
    (nonzeroCarrier presentation).length = presentation.carrier.length - 1 := by
  let : DecidableEq K := presentation.eqDecidable
  have h := length_filter_ne_succ (0 : K) presentation.carrierNodup (presentation.carrierComplete 0)
  change (nonzeroCarrier presentation).length + 1 = presentation.carrier.length at h
  omega0

/-- Filtering a duplicate-free list by `x ≠ 0` preserves `Nodup`. -/
private theorem filter_ne_zero_nodup [DecidableEq K] :
    ∀ {values : List K}, values.Nodup → (values.filter (fun x => decide (x ≠ 0))).Nodup
  | [], _ => List.Pairwise.nil
  | head :: tail, nodup => by
      rcases List.pairwise_cons.mp nodup with ⟨hNotIn, hTail⟩
      by_cases h0 : head = 0
      · rw [Filter.filter_cons_of_neg (predicate := fun x => decide (x ≠ 0))
          (by rw [h0]; intro h; exact of_decide_eq_true h rfl)]
        exact filter_ne_zero_nodup hTail
      · rw [Filter.filter_cons_of_pos (predicate := fun x => decide (x ≠ 0)) (decide_eq_true h0)]
        refine List.pairwise_cons.mpr ⟨?_, filter_ne_zero_nodup hTail⟩
        intro y hy
        exact hNotIn y (Filter.mem_filter.mp hy).1

/-- The nonzero scalar list contains no duplicates. -/
private theorem nonzeroCarrier_nodup : (nonzeroCarrier presentation).Nodup := by
  let : DecidableEq K := presentation.eqDecidable
  exact filter_ne_zero_nodup presentation.carrierNodup

/-- Chart-1 entry `[[1, b], [c, b*c + det]]` with exact determinant `det ≠ 0`. -/
@[expose] def directChartOneEntry (b c det : K) (detNonzero : det ≠ 0) : Matrix2.Invertible K where
  matrix := ⟨1, b, c, b * c + det⟩
  determinantNonzero := by
    have hDet : (⟨1, b, c, b * c + det⟩ : Matrix2 K).determinant = det := by
      unfold Matrix2.determinant
      ring1
    rw [hDet]
    exact detNonzero

/-- Chart-2 entry `[[0, 1], [c, d]]` with exact determinant `-c ≠ 0`. -/
@[expose] def directChartTwoEntry (c d : K) (cNonzero : c ≠ 0) : Matrix2.Invertible K where
  matrix := ⟨0, 1, c, d⟩
  determinantNonzero := by
    have hDet : (⟨0, 1, c, d⟩ : Matrix2 K).determinant = -c := by
      unfold Matrix2.determinant
      ring1
    rw [hDet]
    intro hNeg
    apply cNonzero
    calc
      c = -(-c) := by ring1
      _ = -0 := congrArg Neg.neg hNeg
      _ = 0 := by ring1

/-- Direct chart-1 representatives (`a = 1`, `d = b*c + det`, `det ≠ 0`) without a splitting certificate. -/
@[expose] def directChartOne : List (Matrix2.Invertible K) :=
  letI : DecidableEq K := presentation.eqDecidable
  let carrier := presentation.carrier
  let nonzeros := nonzeroCarrier presentation
  carrier.flatMap fun b =>
    carrier.flatMap fun c =>
      nonzeros.filterMap fun det =>
        if h : det ≠ 0 then some (directChartOneEntry b c det h) else none

/-- Direct chart-2 representatives (`a = 0, b = 1`, `c ≠ 0`) without a splitting certificate. -/
@[expose] def directChartTwo : List (Matrix2.Invertible K) :=
  letI : DecidableEq K := presentation.eqDecidable
  let carrier := presentation.carrier
  let nonzeros := nonzeroCarrier presentation
  nonzeros.flatMap fun c =>
    if h : c ≠ 0 then carrier.map fun d => directChartTwoEntry c d h else []

/-- Direct split-free enumeration of projective invertible 2×2 matrices (`PGL₂(K)`).

Chart 1 normalizes `a = 1` with `d = b*c + det` (`det ≠ 0`); chart 2 normalizes
`a = 0, b = 1` with `c ≠ 0`. Neither chart requires a `TwoSquareRepresentation (-1)`.
-/
@[expose] def directRepresentatives : List (Matrix2.Invertible K) :=
  directChartOne presentation ++ directChartTwo presentation

/-- Normalize an invertible 2×2 matrix directly into `directRepresentatives` without a splitting certificate. -/
@[expose] def directNormalize (value : Matrix2.Invertible K) : Matrix2.Invertible K :=
  letI : DecidableEq K := presentation.eqDecidable
  if ha : value.matrix.a = 0 then
    have hb : value.matrix.b ≠ 0 := by
      intro hb0
      apply value.determinantNonzero
      unfold Matrix2.determinant
      rw [ha, hb0]
      ring1
    let scaled := Matrix2.Invertible.scale value.matrix.b⁻¹ (ExplicitField.inv_ne_zero hb) value
    have hc : scaled.matrix.c ≠ 0 := by
      intro hc0
      apply scaled.determinantNonzero
      change scaled.matrix.a * scaled.matrix.d - scaled.matrix.b * scaled.matrix.c = 0
      have ha' : scaled.matrix.a = 0 := by
        change value.matrix.b⁻¹ * value.matrix.a = 0
        rw [ha, mul_zero]
      rw [ha', hc0]
      ring1
    directChartTwoEntry scaled.matrix.c scaled.matrix.d hc
  else
    let scaled := Matrix2.Invertible.scale value.matrix.a⁻¹ (ExplicitField.inv_ne_zero ha) value
    have hDet : scaled.matrix.d - scaled.matrix.b * scaled.matrix.c ≠ 0 := by
      intro h0
      apply scaled.determinantNonzero
      change scaled.matrix.a * scaled.matrix.d - scaled.matrix.b * scaled.matrix.c = 0
      have ha1 : scaled.matrix.a = 1 := by
        change value.matrix.a⁻¹ * value.matrix.a = 1
        rw [mul_comm]
        exact ExplicitField.mul_inv_cancel _ ha
      rw [ha1, one_mul]
      exact h0
    directChartOneEntry scaled.matrix.b scaled.matrix.c
      (scaled.matrix.d - scaled.matrix.b * scaled.matrix.c) hDet

/-- Helper: `filterMap` on a list of nonzero scalars has the same length as the list. -/
private theorem filterMap_chartOne_length_aux [DecidableEq K] (b c : K) :
    ∀ (l : List K), (∀ x ∈ l, x ≠ 0) →
      (l.filterMap fun det =>
        if h : det ≠ 0 then some (directChartOneEntry b c det h) else none).length = l.length
  | [], _ => rfl
  | head :: tail, hAll => by
      have hHead : head ≠ 0 := hAll head List.mem_cons_self
      have hTail : ∀ x ∈ tail, x ≠ 0 := fun x hx => hAll x (List.mem_cons_of_mem head hx)
      rw [List.filterMap_cons]
      split_ifs
      exact congrArg (· + 1) (filterMap_chartOne_length_aux b c tail hTail)

/-- Helper: `flatMap` length when every fiber has constant length `k`. -/
private theorem length_flatMap_const {α β : Type*} (f : α → List β) (k : Nat) :
    ∀ (l : List α), (∀ x ∈ l, (f x).length = k) → (l.flatMap f).length = l.length * k
  | [], _ => (Nat.zero_mul k).symm
  | head :: tail, hAll => by
      rw [Flatten.flatMap_cons, Append.length_append, hAll head List.mem_cons_self,
        length_flatMap_const f k tail (fun x hx => hAll x (List.mem_cons_of_mem head hx))]
      change k + tail.length * k = (tail.length + 1) * k
      rw [Nat.succ_mul]
      omega0

/-- Helper: `filterMap` membership on a list of nonzero scalars. -/
private theorem mem_filterMap_chartOne_aux [DecidableEq K] (b c : K) (entry : Matrix2.Invertible K) :
    ∀ (l : List K), (∀ x ∈ l, x ≠ 0) →
      ((entry ∈ l.filterMap fun det =>
        if h : det ≠ 0 then some (directChartOneEntry b c det h) else none) ↔
        ∃ (det : K) (h : det ≠ 0), det ∈ l ∧ entry = directChartOneEntry b c det h)
  | [], _ => by
      constructor
      · intro h; nomatch h
      · intro ⟨_, _, hMem, _⟩; nomatch hMem
  | head :: tail, hAll => by
      have hHead : head ≠ 0 := hAll head List.mem_cons_self
      have hTail : ∀ x ∈ tail, x ≠ 0 := fun x hx => hAll x (List.mem_cons_of_mem head hx)
      rw [List.filterMap_cons]
      split_ifs
      dsimp only
      constructor
      · intro hMem
        rcases Membership.mem_cons.mp hMem with rfl | hIn
        · exact ⟨head, hHead, List.mem_cons_self, rfl⟩
        · rcases (mem_filterMap_chartOne_aux b c entry tail hTail).mp hIn with ⟨det, hd, hMem', rfl⟩
          exact ⟨det, hd, List.mem_cons_of_mem head hMem', rfl⟩
      · rintro ⟨det, hd, hMem, rfl⟩
        rcases Membership.mem_cons.mp hMem with rfl | hIn
        · exact Membership.mem_cons.mpr (Or.inl rfl)
        · exact Membership.mem_cons.mpr (Or.inr ((mem_filterMap_chartOne_aux b c _ tail hTail).mpr ⟨det, hd, hIn, rfl⟩))

/-- Helper: `filterMap` membership on `nonzeroCarrier`. -/
private theorem mem_filterMap_chartOne {b c : K} {entry : Matrix2.Invertible K} :
    let : DecidableEq K := presentation.eqDecidable
    entry ∈ ((nonzeroCarrier presentation).filterMap fun det =>
      if h : det ≠ 0 then some (directChartOneEntry b c det h) else none) ↔
      ∃ (det : K) (h : det ≠ 0), entry = directChartOneEntry b c det h := by
  let : DecidableEq K := presentation.eqDecidable
  have hAll : ∀ x ∈ nonzeroCarrier presentation, x ≠ 0 :=
    fun _ hx => (mem_nonzeroCarrier_iff presentation).mp hx
  constructor
  · intro h
    rcases (mem_filterMap_chartOne_aux b c entry (nonzeroCarrier presentation) hAll).mp h with ⟨det, hd, _, rfl⟩
    exact ⟨det, hd, rfl⟩
  · rintro ⟨det, hd, rfl⟩
    exact (mem_filterMap_chartOne_aux b c _ (nonzeroCarrier presentation) hAll).mpr
      ⟨det, hd, (mem_nonzeroCarrier_iff presentation).mpr hd, rfl⟩

/-- Every entry of `directChartOne` has `a = 1`. -/
private theorem directChartOne_cases {entry : Matrix2.Invertible K}
    (member : entry ∈ directChartOne presentation) :
    ∃ (b c det : K) (h : det ≠ 0), entry = directChartOneEntry b c det h := by
  rcases Flatten.mem_flatMap.mp member with ⟨b, _, h1⟩
  rcases Flatten.mem_flatMap.mp h1 with ⟨c, _, h2⟩
  rcases (mem_filterMap_chartOne presentation).mp h2 with ⟨det, hd, rfl⟩
  exact ⟨b, c, det, hd, rfl⟩

/-- Every entry of `directChartTwo` has `a = 0, b = 1`. -/
private theorem directChartTwo_cases {entry : Matrix2.Invertible K}
    (member : entry ∈ directChartTwo presentation) :
    ∃ (c d : K) (h : c ≠ 0), entry = directChartTwoEntry c d h := by
  let : DecidableEq K := presentation.eqDecidable
  rcases Flatten.mem_flatMap.mp member with ⟨c, hcMem, hIn⟩
  have hc : c ≠ 0 := (mem_nonzeroCarrier_iff presentation).mp hcMem
  split_ifs at hIn
  rcases Map.mem_map.mp hIn with ⟨d, _, rfl⟩
  exact ⟨c, d, hc, rfl⟩

/-- Every entry of `directRepresentatives` lies in chart 1 (`a = 1`) or chart 2 (`a = 0, b = 1`). -/
private theorem directRepresentatives_cases {entry : Matrix2.Invertible K}
    (member : entry ∈ directRepresentatives presentation) :
    (∃ (b c det : K) (h : det ≠ 0), entry = directChartOneEntry b c det h) ∨
      (∃ (c d : K) (h : c ≠ 0), entry = directChartTwoEntry c d h) := by
  rcases Membership.mem_append.mp member with h1 | h2
  · exact Or.inl (directChartOne_cases presentation h1)
  · exact Or.inr (directChartTwo_cases presentation h2)

/-- `directNormalize` always returns an entry of `directRepresentatives`. -/
theorem directNormalize_mem (value : Matrix2.Invertible K) :
    directNormalize presentation value ∈ directRepresentatives presentation := by
  let : DecidableEq K := presentation.eqDecidable
  unfold directNormalize directRepresentatives
  split_ifs with ha
  · have hb : value.matrix.b ≠ 0 := by
      intro hb0
      apply value.determinantNonzero
      unfold Matrix2.determinant
      rw [ha, hb0]
      ring1
    let scaled := Matrix2.Invertible.scale value.matrix.b⁻¹ (ExplicitField.inv_ne_zero hb) value
    have hc : scaled.matrix.c ≠ 0 := by
      intro hc0
      apply scaled.determinantNonzero
      change scaled.matrix.a * scaled.matrix.d - scaled.matrix.b * scaled.matrix.c = 0
      have ha' : scaled.matrix.a = 0 := by
        change value.matrix.b⁻¹ * value.matrix.a = 0
        rw [ha, mul_zero]
      rw [ha', hc0]
      ring1
    apply Membership.mem_append.mpr
    apply Or.inr
    unfold directChartTwo
    apply Flatten.mem_flatMap.mpr
    refine ⟨scaled.matrix.c, (mem_nonzeroCarrier_iff presentation).mpr hc, ?_⟩
    split_ifs
    exact Map.mem_map.mpr ⟨scaled.matrix.d, presentation.carrierComplete _, rfl⟩
  · let scaled := Matrix2.Invertible.scale value.matrix.a⁻¹ (ExplicitField.inv_ne_zero ha) value
    apply Membership.mem_append.mpr
    apply Or.inl
    unfold directChartOne
    apply Flatten.mem_flatMap.mpr
    refine ⟨scaled.matrix.b, presentation.carrierComplete _, ?_⟩
    apply Flatten.mem_flatMap.mpr
    refine ⟨scaled.matrix.c, presentation.carrierComplete _, ?_⟩
    exact (mem_filterMap_chartOne presentation).mpr
      ⟨scaled.matrix.d - scaled.matrix.b * scaled.matrix.c, _, rfl⟩

/-- `directNormalize` preserves projective equivalence with the original input matrix. -/
theorem equivalent_directNormalize (value : Matrix2.Invertible K) :
    value.Equivalent (directNormalize presentation value) := by
  let : DecidableEq K := presentation.eqDecidable
  unfold directNormalize
  split_ifs with ha
  · have hb : value.matrix.b ≠ 0 := by
      intro hb0
      apply value.determinantNonzero
      unfold Matrix2.determinant
      rw [ha, hb0]
      ring1
    refine ⟨value.matrix.b⁻¹, ExplicitField.inv_ne_zero hb, ?_⟩
    apply Matrix2.ext
    · change (0 : K) = value.matrix.b⁻¹ * value.matrix.a
      rw [ha, mul_zero]
    · change (1 : K) = value.matrix.b⁻¹ * value.matrix.b
      rw [mul_comm]
      exact (ExplicitField.mul_inv_cancel _ hb).symm
    · rfl
    · rfl
  · refine ⟨value.matrix.a⁻¹, ExplicitField.inv_ne_zero ha, ?_⟩
    apply Matrix2.ext
    · change (1 : K) = value.matrix.a⁻¹ * value.matrix.a
      rw [mul_comm]
      exact (ExplicitField.mul_inv_cancel _ ha).symm
    · rfl
    · rfl
    · change value.matrix.a⁻¹ * value.matrix.b * (value.matrix.a⁻¹ * value.matrix.c) +
        (value.matrix.a⁻¹ * value.matrix.d - value.matrix.a⁻¹ * value.matrix.b * (value.matrix.a⁻¹ * value.matrix.c)) =
        value.matrix.a⁻¹ * value.matrix.d
      ring1

/-- Two listed direct matrix representatives in the same projective class are equal. -/
theorem direct_eq_of_equivalent {left right : Matrix2.Invertible K}
    (leftMember : left ∈ directRepresentatives presentation)
    (rightMember : right ∈ directRepresentatives presentation)
    (equivalent : left.Equivalent right) : left = right := by
  rcases equivalent with ⟨factor, _, hScale⟩
  rcases directRepresentatives_cases presentation leftMember with
    ⟨lb, lc, ldet, _, rfl⟩ | ⟨lc, ld, _, rfl⟩
  · rcases directRepresentatives_cases presentation rightMember with
      ⟨rb, rc, rdet, _, rfl⟩ | ⟨rc, rd, _, rfl⟩
    · have ha : (1 : K) = factor * 1 := congrArg Matrix2.a hScale
      have hf : factor = 1 := (mul_one factor).symm.trans ha.symm
      rw [hf, Matrix2.scalarScale_one] at hScale
      exact Matrix2.Invertible.eq_of_matrix_eq hScale.symm
    · have ha : (0 : K) = factor * 1 := congrArg Matrix2.a hScale
      have hf0 : factor = 0 := (mul_one factor).symm.trans ha.symm
      have hb : (1 : K) = factor * lb := congrArg Matrix2.b hScale
      rw [hf0, zero_mul] at hb
      exact False.elim (presentation.one_ne_zero hb)
  · rcases directRepresentatives_cases presentation rightMember with
      ⟨rb, rc, rdet, _, rfl⟩ | ⟨rc, rd, _, rfl⟩
    · have ha : (1 : K) = factor * 0 := congrArg Matrix2.a hScale
      rw [mul_zero] at ha
      exact False.elim (presentation.one_ne_zero ha)
    · have hb : (1 : K) = factor * 1 := congrArg Matrix2.b hScale
      have hf : factor = 1 := (mul_one factor).symm.trans hb.symm
      rw [hf, Matrix2.scalarScale_one] at hScale
      exact Matrix2.Invertible.eq_of_matrix_eq hScale.symm

/-- Helper: `Nodup` of a `flatMap` whose fibers are pairwise-disjoint and duplicate-free. -/
private theorem nodup_flatMap_disjoint {α β : Type*} {f : α → List β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, (f x).Nodup) →
      (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z ∈ f x, z ∉ f y) → (l.flatMap f).Nodup
  | [], _, _, _ => List.Pairwise.nil
  | head :: tail, nodup, hFiberNodup, hDisj => by
      rcases List.pairwise_cons.mp nodup with ⟨hHeadNotIn, hTailNodup⟩
      rw [Flatten.flatMap_cons]
      apply Nodup.nodup_append
      · exact hFiberNodup head List.mem_cons_self
      · exact nodup_flatMap_disjoint hTailNodup
          (fun x hx => hFiberNodup x (List.mem_cons_of_mem head hx))
          (fun x hx y hy hne => hDisj x (List.mem_cons_of_mem head hx) y (List.mem_cons_of_mem head hy) hne)
      · intro left hLeft right hRight hEq
        rcases Flatten.mem_flatMap.mp hRight with ⟨y, hyMem, hyIn⟩
        have hne : head ≠ y := hHeadNotIn y hyMem
        exact hDisj head List.mem_cons_self y (List.mem_cons_of_mem head hyMem) hne left hLeft (hEq ▸ hyIn)

/-- Helper: `Nodup` for chart-1 `filterMap` over a duplicate-free list of nonzero determinants. -/
private theorem filterMap_chartOne_nodup_aux [DecidableEq K] (b c : K) :
    ∀ (l : List K), l.Nodup → (∀ x ∈ l, x ≠ 0) →
      (l.filterMap fun det =>
        if h : det ≠ 0 then some (directChartOneEntry b c det h) else none).Nodup
  | [], _, _ => List.Pairwise.nil
  | head :: tail, hNodup, hAll => by
      rcases List.pairwise_cons.mp hNodup with ⟨hNotIn, hTailNodup⟩
      have hHead : head ≠ 0 := hAll head List.mem_cons_self
      have hTail : ∀ x ∈ tail, x ≠ 0 := fun x hx => hAll x (List.mem_cons_of_mem head hx)
      rw [List.filterMap_cons]
      split_ifs
      dsimp only
      refine List.pairwise_cons.mpr ⟨?_, filterMap_chartOne_nodup_aux b c tail hTailNodup hTail⟩
      intro y hy hEq
      rcases (mem_filterMap_chartOne_aux b c y tail hTail).mp hy with ⟨det, _, hDetMem, rfl⟩
      have hdEq : b * c + head = b * c + det := congrArg (fun m => m.matrix.d) hEq
      have hHeadDet : head = det := by
        calc
          head = (b * c + head) - b * c := by ring1
          _ = (b * c + det) - b * c := congrArg (· - b * c) hdEq
          _ = det := by ring1
      exact hNotIn det hDetMem hHeadDet

/-- The direct split-free projective matrix list has no duplicates. -/
theorem directRepresentatives_nodup : (directRepresentatives presentation).Nodup := by
  let : DecidableEq K := presentation.eqDecidable
  unfold directRepresentatives
  apply Nodup.nodup_append
  · unfold directChartOne
    apply nodup_flatMap_disjoint presentation.carrierNodup
    · intro b _
      apply nodup_flatMap_disjoint presentation.carrierNodup
      · intro c _
        exact filterMap_chartOne_nodup_aux b c (nonzeroCarrier presentation)
          (nonzeroCarrier_nodup presentation)
          (fun _ hx => (mem_nonzeroCarrier_iff presentation).mp hx)
      · intro c₁ _ c₂ _ hne z hz1 hz2
        rcases (mem_filterMap_chartOne presentation).mp hz1 with ⟨_, _, rfl⟩
        rcases (mem_filterMap_chartOne presentation).mp hz2 with ⟨_, _, hEq⟩
        exact hne (congrArg (fun m => m.matrix.c) hEq)
    · intro b₁ _ b₂ _ hne z hz1 hz2
      rcases Flatten.mem_flatMap.mp hz1 with ⟨c₁, _, h1⟩
      rcases (mem_filterMap_chartOne presentation).mp h1 with ⟨_, _, rfl⟩
      rcases Flatten.mem_flatMap.mp hz2 with ⟨c₂, _, h2⟩
      rcases (mem_filterMap_chartOne presentation).mp h2 with ⟨_, _, hEq⟩
      exact hne (congrArg (fun m => m.matrix.b) hEq)
  · unfold directChartTwo
    apply nodup_flatMap_disjoint (nonzeroCarrier_nodup presentation)
    · intro c hcMem
      have hc : c ≠ 0 := (mem_nonzeroCarrier_iff presentation).mp hcMem
      split_ifs
      exact Nodup.nodup_map_of_injective (fun _ _ hEq => congrArg (fun m => m.matrix.d) hEq)
        presentation.carrierNodup
    · intro c₁ hc1 c₂ hc2 hne z hz1 hz2
      have h1 : c₁ ≠ 0 := (mem_nonzeroCarrier_iff presentation).mp hc1
      have h2 : c₂ ≠ 0 := (mem_nonzeroCarrier_iff presentation).mp hc2
      split_ifs at hz1
      split_ifs at hz2
      rcases Map.mem_map.mp hz1 with ⟨_, _, rfl⟩
      rcases Map.mem_map.mp hz2 with ⟨_, _, hEq⟩
      exact hne (congrArg (fun m => m.matrix.c) hEq.symm)
  · intro left hLeft right hRight hEq
    rcases directChartOne_cases presentation hLeft with ⟨_, _, _, _, rfl⟩
    rcases directChartTwo_cases presentation hRight with ⟨_, _, _, rfl⟩
    exact presentation.one_ne_zero (congrArg (fun m => m.matrix.a) hEq)

/-- The direct split-free projective matrix list has exact order `q(q² - 1)`. -/
theorem directRepresentatives_length :
    (directRepresentatives presentation).length = presentation.carrier.length *
      (presentation.carrier.length * presentation.carrier.length - 1) := by
  let : DecidableEq K := presentation.eqDecidable
  let q := presentation.carrier.length
  have hqPos : 1 ≤ q := by
    have h0 : (0 : K) ∈ presentation.carrier := presentation.carrierComplete 0
    cases hC : presentation.carrier with
    | nil => rw [hC] at h0; nomatch h0
    | cons _ tail =>
        have : q = tail.length + 1 := congrArg List.length hC
        omega0
  have h1 : (directChartOne presentation).length = q * (q * (q - 1)) := by
    unfold directChartOne
    rw [length_flatMap_const _ (q * (q - 1)) presentation.carrier]
    intro b _
    rw [length_flatMap_const _ (q - 1) presentation.carrier]
    intro c _
    exact (filterMap_chartOne_length_aux b c (nonzeroCarrier presentation)
      (fun _ hx => (mem_nonzeroCarrier_iff presentation).mp hx)).trans
      (nonzeroCarrier_length presentation)
  have h2 : (directChartTwo presentation).length = (q - 1) * q := by
    unfold directChartTwo
    rw [length_flatMap_const _ q (nonzeroCarrier presentation), nonzeroCarrier_length presentation]
    intro c hcMem
    have hc : c ≠ 0 := (mem_nonzeroCarrier_iff presentation).mp hcMem
    split_ifs
    exact Map.length_map _ _
  unfold directRepresentatives
  rw [Append.length_append, h1, h2]
  have hq : q - 1 + 1 = q := Nat.sub_add_cancel hqPos
  have hSq : q * q - 1 + 1 = q * q := by
    have h1le : 1 ≤ q * q := Nat.mul_le_mul hqPos hqPos
    exact Nat.sub_add_cancel h1le
  have hEq : q * (q * (q - 1)) + (q - 1) * q + q = q * (q * q - 1) + q := by
    calc
      q * (q * (q - 1)) + (q - 1) * q + q
          = q * (q * (q - 1)) + ((q - 1) * q + q) := by omega0
      _ = q * (q * (q - 1)) + ((q - 1) + 1) * q := by rw [Nat.succ_mul]
      _ = q * (q * (q - 1)) + q * q := by rw [hq]
      _ = q * (q * (q - 1) + q) := by rw [← Nat.mul_add]
      _ = q * (q * (q - 1) + q * 1) := by rw [Nat.mul_one]
      _ = q * (q * ((q - 1) + 1)) := by rw [← Nat.mul_add]
      _ = q * (q * q) := by rw [hq]
      _ = q * ((q * q - 1) + 1) := by rw [hSq]
      _ = q * (q * q - 1) + q * 1 := by rw [Nat.mul_add]
      _ = q * (q * q - 1) + q := by rw [Nat.mul_one]
  exact Nat.add_right_cancel hEq

end Purelib.Geometry.Projective.Matrix.Finite
