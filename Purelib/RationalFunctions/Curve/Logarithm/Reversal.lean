module

public import Purelib.RationalFunctions.Curve.Logarithm
public import Purelib.Integration.Path.Primitive.Reversal
import Purelib.Integration.Path.Primitive
import Purelib.Data.List.Path
import Purelib.Integration.Program.Comparison
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
public import Purelib.RationalFunctions.Ascending.Rational.Affine
public import Purelib.Geometry.Rational.Plane.Turn.Path.Branch.Mixed.Restrictions
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Stationary
import Purelib.RationalFunctions.Ascending.Rational.Substitution
import Purelib.RationalFunctions.Curve.Logarithm.Parameterization.Monotone
public import Purelib.Polynomial.Clearance.Pair.Operations
public import Purelib.Data.Vector.Dependent
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Descending physical logarithm source cells

The original forward cell remains the parent. A certified view retains its
actual descending rational map and genuinely reversed primitive edge. This
adds the orientation unavailable in the forward-only parameterization
without duplicating its chart, coverage or source-program owners.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Integration.Path.Primitive (PrimitiveEdge)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

namespace Parameterization

/-- A descending map reads the original map and negative derivative at the complementary parameter.

These are local algebraic/domain claims on the original rational maps.
They assert neither a source-integral value nor a branch discrepancy.
-/
@[expose] def ReversalLaw (original reversed : RationalPolynomial) : Prop :=
  ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
    reversed.Defined (Gaussian.Cast.Path.ofCoordinate parameter) ∧
      reversed.eval (Gaussian.Cast.Path.ofCoordinate parameter) =
        original.eval (Gaussian.Cast.Path.ofCoordinate (1 - parameter)) ∧
      reversed.derivativeEval (Gaussian.Cast.Path.ofCoordinate parameter) =
        -original.derivativeEval (Gaussian.Cast.Path.ofCoordinate (1 - parameter))

/-- Actual rational composition with a retained affine reflection reverses its original unit parameter.

The supplied maps retain their original factory equations. Whole-unit
domain evidence and the formal composition derivative derive the signed
map relation without constructing another parameter or source programme.
-/
theorem reversal_of_compose (original reversal composite : RationalPolynomial)
    (defined : ∀ parameter : Rational, 0 ≤ parameter → parameter ≤ 1 →
      original.Defined (Gaussian.Cast.Path.ofCoordinate parameter))
    (reversalOriginal : reversal = RationalPolynomial.affine 1 (-1))
    (compositeOriginal : composite = RationalPolynomial.compose original reversal) :
    ReversalLaw original composite := by
  intro parameter lower upper
  have complementLower := Arithmetic.sub_nonneg_direct upper
  have complementUpper : 1 - parameter ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (show (1 : Rational) - 0 = 1 by ring1)
  have sourceDefined := defined (1 - parameter) complementLower complementUpper
  have parameterValue : reversal.eval (Gaussian.Cast.Path.ofCoordinate parameter) =
      Gaussian.Cast.Path.ofCoordinate (1 - parameter) := by
    rewrite [reversalOriginal]
    change (RationalPolynomial.affine 1 (-1)).eval (⟨parameter, 0⟩ : Canonical) = _
    rewrite [RationalPolynomial.affine_eval]
    apply Gaussian.Basic.ext
    · change 1 + (-1) * parameter = 1 - parameter
      ring1
    · rfl
  have innerDefined : reversal.Defined (Gaussian.Cast.Path.ofCoordinate parameter) :=
    reversalOriginal.symm ▸ RationalPolynomial.affine_defined 1 (-1) (Gaussian.Cast.Path.ofCoordinate parameter)
  have outerDefined : original.Defined (reversal.eval (Gaussian.Cast.Path.ofCoordinate parameter)) :=
    parameterValue.symm ▸ sourceDefined
  refine ⟨?_, ?_, ?_⟩
  · rewrite [compositeOriginal]
    exact RationalPolynomial.compose_defined _ _ _ innerDefined outerDefined
  · rewrite [compositeOriginal, RationalPolynomial.compose_eval _ _ _ innerDefined outerDefined, parameterValue]
    rfl
  · rewrite [compositeOriginal, RationalPolynomial.compose_derivativeEval _ _ _ innerDefined outerDefined,
      parameterValue, reversalOriginal, RationalPolynomial.affine_derivativeEval]
    apply Gaussian.Basic.ext
    all_goals simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im]
    all_goals ring1

end Parameterization

namespace Admission

/-- Whole-cell logarithmic differential admission reverses with its actual map, coefficients and unchanged payment. -/
theorem reverseParameter {curve : RationalCurve} {differential : Differential curve}
    {program : RefinementProgram} {original reversed : RationalPolynomial}
    (admission : Admission differential program original)
    (relation : Parameterization.ReversalLaw original reversed) :
    Admission differential program.reverseParameter reversed := by
  let reading := fun time : Rational =>
    (differential.tangent (original.eval (Gaussian.Cast.Path.ofCoordinate time)).re /
      curve.point (original.eval (Gaussian.Cast.Path.ofCoordinate time)).re) *
        original.derivativeEval (Gaussian.Cast.Path.ofCoordinate time)
  have bounded : ∀ depth parameter, 0 ≤ parameter → parameter ≤ 1 → ∀ cell,
      cell ∈ (program.model depth).cells →
        Gaussian.Norm.Basic.normSq
          (cell.displacement * Polynomial.Ascending.Gaussian.Evaluation.eval cell.polynomial
            (Gaussian.Cast.Path.ofCoordinate parameter) - reading parameter) ≤ cell.weightedAllowance := by
    intro depth parameter lower upper cell member
    exact (admission depth parameter lower upper).2.2 cell member
  intro depth parameter lower upper
  have complementLower := Arithmetic.sub_nonneg_direct upper
  have complementUpper : 1 - parameter ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (show (1 : Rational) - 0 = 1 by ring1)
  have actual := admission depth (1 - parameter) complementLower complementUpper
  have mapReading := relation parameter lower upper
  refine ⟨?_, ?_, ?_⟩
  · rw [mapReading.2.1]
    exact actual.1
  · rw [mapReading.2.1]
    exact actual.2.1
  intro cell member
  have negative :
      (differential.tangent (reversed.eval (Gaussian.Cast.Path.ofCoordinate parameter)).re /
        curve.point (reversed.eval (Gaussian.Cast.Path.ofCoordinate parameter)).re) *
          reversed.derivativeEval (Gaussian.Cast.Path.ofCoordinate parameter) = -reading (1 - parameter) := by
    rw [mapReading.2.1, mapReading.2.2]
    dsimp only [reading]
    ring1
  rw [negative]
  exact RefinementProgram.reverseParameter_weighted_error program reading bounded
    depth parameter lower upper cell member

end Admission

namespace Cell

/-- Bind a descending map and edge to the genuine reversal of the exact original forward cell. -/
@[expose] def ReversalLaw {curve : RationalCurve} {differential : Differential curve}
    {source target : BranchAt curve} (cell : Cell differential source target) (data : CellData target source) : Prop :=
  data.2 = (primitive cell).reverseParameter ∧ Parameterization.ReversalLaw (map cell) data.1

/-- A retained descending view indexed by its original forward physical source cell.

The original cell already owns forward coverage and source FTC. This view
keeps its transformed map and genuinely reversed edge once; their exact
relations derive descending coverage, differential admission and FTC.
-/
abbrev Reversal {curve : RationalCurve} {differential : Differential curve}
    {source target : BranchAt curve} (cell : Cell differential source target) :=
  { data : CellData target source // ReversalLaw cell data }

namespace Reversal

variable {curve : RationalCurve} {differential : Differential curve} {source target : BranchAt curve}
variable {cell : Cell differential source target}

/-- Adopt supplied genuine reversal caches with their exact original-cell relation. -/
@[expose] def ofData (cell : Cell differential source target) (data : CellData target source)
    (relation : ReversalLaw cell data) : Reversal cell := ⟨data, relation⟩

/-- Retain a supplied descending physical map and compute the genuine original primitive-edge reversal once. -/
@[expose] def ofMap (cell : Cell differential source target) (reversed : RationalPolynomial)
    (relation : Parameterization.ReversalLaw (Cell.map cell) reversed) : Reversal cell :=
  let edge := (Cell.primitive cell).reverseParameter
  ofData cell ⟨reversed, edge⟩ ⟨rfl, relation⟩

/-- Read the same retained descending rational map. -/
@[expose] def map (reversed : Reversal cell) : RationalPolynomial := reversed.val.1

/-- Read the same retained actual reversed primitive edge and all its source caches. -/
@[expose] def primitive (reversed : Reversal cell) : PrimitiveEdge (BranchAt.output target) (BranchAt.output source) :=
  reversed.val.2

/-- The descending-cell builder adopts its supplied physical map literally. -/
theorem ofMap_map (cell : Cell differential source target) (reversed : RationalPolynomial)
    (relation : Parameterization.ReversalLaw (Cell.map cell) reversed) :
    map (ofMap cell reversed relation) = reversed := rfl

/-- The retained descending edge has the exact genuine original primitive-edge reversal. -/
theorem primitive_eq (reversed : Reversal cell) : primitive reversed = (Cell.primitive cell).reverseParameter :=
  reversed.property.1

/-- The actual forward and supplied descending source outputs cancel without rebuilding either program.

The original stage-reversal identity proves negative samples for the two
retained programs. Their own operational views derive the cancellation;
neither a new endpoint branch nor another reversed program is constructed.
-/
def output_zero (reversed : Reversal cell) :
    Equivalence.NamedEquivalent
      (CoherentNamed.add (Cell.primitive cell).program.output (primitive reversed).program.output).name
      (CoherentNamed.Coherence.exact 0).name := by
  have samples (stage : Nat) : ((primitive reversed).program.model stage).integralSample =
      -((Cell.primitive cell).program.model stage).integralSample := by
    rewrite [primitive_eq, PrimitiveEdge.reverseParameter_program]
    exact RefinementProgram.reverseParameter_integralSample _ stage
  exact (Congruence.coherentAdd_respects _ _ _ _ (Equivalence.NamedEquivalent.refl _)
    (Integration.Program.Comparison.refinementProgram_output_negative_of_samples
      (Cell.primitive cell).program (primitive reversed).program samples)).trans
        (Arithmetic.Neg.coherentAdd_neg_right _)

/-- The retained descending map has its original point and negative-Jacobian relation. -/
theorem relation (reversed : Reversal cell) : Parameterization.ReversalLaw (Cell.map cell) (map reversed) :=
  reversed.property.2

/-- Each descending source cell admits the actual physical differential with its original payment. -/
theorem admission (reversed : Reversal cell) : Admission differential (primitive reversed).program (map reversed) := by
  rw [primitive_eq, PrimitiveEdge.reverseParameter_program]
  exact Admission.reverseParameter (Cell.admission cell) (relation reversed)

/-- The retained descending map is defined on its complete original unit cell. -/
theorem defined (reversed : Reversal cell) (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    (map reversed).Defined (Gaussian.Cast.Path.ofCoordinate parameter) := (relation reversed parameter lower upper).1

/-- The descending map starts at the actual original forward target. -/
theorem first (reversed : Reversal cell) :
    (map reversed).eval (Gaussian.Cast.Path.ofCoordinate 0) = Gaussian.Cast.Path.ofCoordinate target.time := by
  have reading := (relation reversed 0 (by decide) (by decide)).2.1
  rw [show (1 : Rational) - 0 = 1 by decide] at reading
  exact reading.trans (Cell.parameterization cell).last

/-- The descending map ends at the actual original forward source. -/
theorem last (reversed : Reversal cell) :
    (map reversed).eval (Gaussian.Cast.Path.ofCoordinate 1) = Gaussian.Cast.Path.ofCoordinate source.time := by
  have reading := (relation reversed 1 (by decide) (by decide)).2.1
  rw [show (1 : Rational) - 1 = 0 by decide] at reading
  exact reading.trans (Cell.parameterization cell).first

/-- Every actual descending reading stays within the same original physical interval. -/
theorem range (reversed : Reversal cell) (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    source.time ≤ ((map reversed).eval (Gaussian.Cast.Path.ofCoordinate parameter)).re ∧
      ((map reversed).eval (Gaussian.Cast.Path.ofCoordinate parameter)).re ≤ target.time := by
  rw [(relation reversed parameter lower upper).2.1]
  exact (Cell.parameterization cell).range (1 - parameter) (Arithmetic.sub_nonneg_direct upper)
    ((Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (show (1 : Rational) - 0 = 1 by ring1))

/-- Every original physical interval point has a constructive preimage in the actual descending map. -/
theorem covers (reversed : Reversal cell) (time : Rational) (lower : source.time ≤ time) (upper : time ≤ target.time) :
    ∃ parameter : Rational, 0 ≤ parameter ∧ parameter ≤ 1 ∧
      (map reversed).eval (Gaussian.Cast.Path.ofCoordinate parameter) = Gaussian.Cast.Path.ofCoordinate time := by
  obtain ⟨parameter, insideLower, insideUpper, reading⟩ := (Cell.parameterization cell).covers time lower upper
  have complementLower := Arithmetic.sub_nonneg_direct insideUpper
  have complementUpper : 1 - parameter ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct insideLower 1).trans_eq (show (1 : Rational) - 0 = 1 by ring1)
  refine ⟨1 - parameter, complementLower, complementUpper, ?_⟩
  rw [(relation reversed (1 - parameter) complementLower complementUpper).2.1,
    show (1 : Rational) - (1 - parameter) = parameter by ring1]
  exact reading

/-- The descending Jacobian is nonpositive by the original forward orientation and its actual negated derivative. -/
theorem backward (reversed : Reversal cell) (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    ((map reversed).derivativeEval (Gaussian.Cast.Path.ofCoordinate parameter)).re ≤ 0 := by
  rw [(relation reversed parameter lower upper).2.2]
  have forward := (Cell.parameterization cell).forward (1 - parameter) (Arithmetic.sub_nonneg_direct upper)
    ((Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (show (1 : Rational) - 0 = 1 by ring1))
  exact (Arithmetic.neg_le_neg_direct forward).trans_eq (by decide)

/-- The exact original physical curve remains nonzero throughout the same retained descending cell. -/
theorem nonzero (reversed : Reversal cell) (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    curve.point ((map reversed).eval (Gaussian.Cast.Path.ofCoordinate parameter)).re ≠ 0 :=
  (admission reversed 0 parameter lower upper).2.1

end Reversal

/-- Choose either an original forward cell or a supplied genuine reversal of its original opposite cell.

Both alternatives retain the actual map, chart endpoints, program and
completed leaf FTC. The choice records orientation without replacing any
of those original owners or inferring it from endpoint ordering.
-/
abbrev Oriented {curve : RationalCurve} (differential : Differential curve)
    (source target : BranchAt curve) :=
  Cell differential source target ⊕ ((parent : Cell differential target source) × Reversal parent)

namespace Oriented

variable {curve : RationalCurve} {differential : Differential curve} {source target : BranchAt curve}

/-- Retain an actual original forward cell as one oriented occurrence. -/
@[expose] def forward (cell : Cell differential source target) : Oriented differential source target := .inl cell

/-- Retain both the original opposite cell and its supplied genuine reversal as one oriented occurrence. -/
@[expose] def backward (cell : Cell differential target source) (reversed : Reversal cell) :
    Oriented differential source target := .inr ⟨cell, reversed⟩

/-- Select the actual retained physical map according to the supplied orientation. -/
@[expose] def map : Oriented differential source target → RationalPolynomial
  | .inl cell => Cell.map cell
  | .inr reversed => Reversal.map reversed.2

/-- Select the same original primitive edge and its completed leaf FTC. -/
@[expose] def primitive : Oriented differential source target →
    PrimitiveEdge (BranchAt.output source) (BranchAt.output target)
  | .inl cell => Cell.primitive cell
  | .inr reversed => Reversal.primitive reversed.2

/-- Read the actual supplied orientation, including the choice made for a zero-width cell. -/
@[expose] def isBackward : Oriented differential source target → Bool
  | .inl _ => false
  | .inr _ => true

/-- A forward occurrence selects the supplied original primitive edge literally. -/
theorem forward_primitive (cell : Cell differential source target) :
    primitive (forward cell) = Cell.primitive cell := rfl

/-- A backward occurrence selects the supplied original reversed edge literally. -/
theorem backward_primitive (cell : Cell differential target source) (reversed : Reversal cell) :
    primitive (backward cell reversed) = Reversal.primitive reversed := rfl

/-- Each chosen occurrence admits the same physical differential with its actual signed parameter map. -/
theorem admission (cell : Oriented differential source target) :
    Admission differential (primitive cell).program (map cell) := by
  cases cell with
  | inl cell => exact Cell.admission cell
  | inr reversed => exact Reversal.admission reversed.2

/-- The actual chosen map is defined on its complete original unit cell. -/
theorem defined (cell : Oriented differential source target) (parameter : Rational)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    (map cell).Defined (Gaussian.Cast.Path.ofCoordinate parameter) := by
  cases cell with
  | inl cell => exact (Cell.parameterization cell).defined parameter lower upper
  | inr reversed => exact Reversal.defined reversed.2 parameter lower upper

/-- The selected original forward or reversed map reads genuine real physical parameters on its complete cell. -/
theorem real (cell : Oriented differential source target) (parameter : Rational)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    ((map cell).eval (Gaussian.Cast.Path.ofCoordinate parameter)).im = 0 := by
  cases cell with
  | inl cell => exact (Cell.parameterization cell).real parameter lower upper
  | inr reversed =>
      dsimp only [map]
      rewrite [(Reversal.relation reversed.2 parameter lower upper).2.1]
      exact (Cell.parameterization reversed.1).real (1 - parameter) (Arithmetic.sub_nonneg_direct upper)
        ((Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1))

/-- The actual chosen map starts at the supplied original source branch parameter. -/
theorem first (cell : Oriented differential source target) :
    (map cell).eval (Gaussian.Cast.Path.ofCoordinate 0) = Gaussian.Cast.Path.ofCoordinate source.time := by
  cases cell with
  | inl cell => exact (Cell.parameterization cell).first
  | inr reversed => exact Reversal.first reversed.2

/-- The actual chosen map ends at the supplied original target branch parameter. -/
theorem last (cell : Oriented differential source target) :
    (map cell).eval (Gaussian.Cast.Path.ofCoordinate 1) = Gaussian.Cast.Path.ofCoordinate target.time := by
  cases cell with
  | inl cell => exact (Cell.parameterization cell).last
  | inr reversed => exact Reversal.last reversed.2

/-- The same original physical curve excludes zero on every chosen signed unit cell. -/
theorem nonzero (cell : Oriented differential source target) (parameter : Rational)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    curve.point ((map cell).eval (Gaussian.Cast.Path.ofCoordinate parameter)).re ≠ 0 :=
  (admission cell 0 parameter lower upper).2.1

/-- Every point between the original physical endpoints has an actual preimage on the selected map.

The two bounds follow the supplied orientation. A backward occurrence uses
its retained parent cell's coverage and the actual complementary parameter.
-/
theorem covers (cell : Oriented differential source target) (time : Rational)
    (inside : if isBackward cell then target.time ≤ time ∧ time ≤ source.time
      else source.time ≤ time ∧ time ≤ target.time) :
    ∃ parameter : Rational, 0 ≤ parameter ∧ parameter ≤ 1 ∧
      (map cell).eval (Gaussian.Cast.Path.ofCoordinate parameter) = Gaussian.Cast.Path.ofCoordinate time := by
  cases cell with
  | inl cell => exact (Cell.parameterization cell).covers time inside.1 inside.2
  | inr reversed => exact Reversal.covers reversed.2 time inside.1 inside.2

/-- The sorted physical interval owned by the selected original cell. -/
@[expose] def physicalInterval : Oriented differential source target → Rat.Interval.Bounds
  | .inl cell => ⟨source.time, target.time, (Cell.parameterization cell).ordered⟩
  | .inr reversed => ⟨target.time, source.time, (Cell.parameterization reversed.1).ordered⟩

/-- The exact edge carrying the selected restriction's forward cover. -/
@[expose] def coverEdge {start stop : Rational} (prepared : Turning.Prepared curve start stop) :
    Oriented prepared.differential source target → PolynomialEdge
  | .inl _ => prepared.edge.restrict source.time target.time
  | .inr _ => (prepared.edge.restrict source.time target.time).reverse

/-- Every cut of the supplied original restriction cover has a preimage under the selected map.

The cover remains indexed by the actual restriction's forward comparison and sorted physical interval;
the witness lies in the original unit interval and reads the real coordinate of
the retained forward or reversed rational map.
-/
theorem cutPreimages {start stop : Rational} (prepared : Turning.Prepared curve start stop)
    (cell : Oriented prepared.differential source target)
    (cover : Cover (coverEdge prepared cell) (physicalInterval cell)) :
    Cover.CutPreimages cover
      (fun parameter => ((map cell).eval (Gaussian.Cast.Path.ofCoordinate parameter)).re)
      ⟨0, 1, by decide⟩ := by
  apply Cover.CutPreimages.ofCoverage
  intro time inside
  have physical : if isBackward cell then target.time ≤ time ∧ time ≤ source.time
      else source.time ≤ time ∧ time ≤ target.time := by
    cases cell with
    | inl original => exact inside
    | inr reversed => exact inside
  obtain ⟨parameter, lower, upper, reading⟩ := covers cell time physical
  exact ⟨parameter, ⟨lower, upper⟩, congrArg Gaussian.Basic.re reading⟩

/-- Read the selected map in increasing physical order on the unit interval.

A backward occurrence retains its selected reversed map and reads it at the
complementary parameter; its traversal orientation is unchanged.
-/
@[expose] def sortedReading (cell : Oriented differential source target) (parameter : Rational) : Rational :=
  ((map cell).eval (Gaussian.Cast.Path.ofCoordinate
    (if isBackward cell then 1 - parameter else parameter))).re

/-- A forward sorted reading is the original selected map reading. -/
theorem sortedReading_forward (cell : Cell differential source target) (parameter : Rational) :
    sortedReading (forward cell) parameter =
      ((Cell.map cell).eval (Gaussian.Cast.Path.ofCoordinate parameter)).re := rfl

/-- A backward sorted reading is the original descending map at the complementary parameter. -/
theorem sortedReading_backward (cell : Cell differential target source) (reversed : Reversal cell)
    (parameter : Rational) : sortedReading (backward cell reversed) parameter =
      ((Reversal.map reversed).eval (Gaussian.Cast.Path.ofCoordinate (1 - parameter))).re := rfl

/-- The sorted reading of a backward cell agrees with its retained parent map on the unit interval. -/
theorem sortedReading_backward_parent (cell : Cell differential target source) (reversed : Reversal cell)
    (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    sortedReading (backward cell reversed) parameter =
      ((Cell.map cell).eval (Gaussian.Cast.Path.ofCoordinate parameter)).re := by
  rw [sortedReading_backward, (Reversal.relation reversed (1 - parameter)
    (Arithmetic.sub_nonneg_direct upper)
    ((Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1))).2.1]
  have complement : (1 : Rational) - (1 - parameter) = parameter := by ring1
  rw [complement]

/-- The original restriction cover has a recursively ordered lift in sorted physical order.

The original forward map supplies monotonicity and coverage. For a backward
cell the retained reversal law transports both to the selected descending map
at the complementary parameter, over the same reversed restriction cover.
-/
theorem cutLift {start stop : Rational} (prepared : Turning.Prepared curve start stop)
    (cell : Oriented prepared.differential source target)
    (cover : Cover (coverEdge prepared cell) (physicalInterval cell)) :
    Cover.CutLift cover (sortedReading cell) 0 1 := by
  cases cell with
  | inl original =>
      apply Cover.CutLift.ofCutPreimages cover (sortedReading (forward original)) ⟨0, 1, by decide⟩
      · exact congrArg Gaussian.Basic.re (Cell.parameterization original).first
      · exact congrArg Gaussian.Basic.re (Cell.parameterization original).last
      · intro first last firstInside lastInside ordered
        exact Parameterization.monotone (Cell.parameterization original)
          firstInside.1 firstInside.2 lastInside.1 lastInside.2 ordered
      · exact cutPreimages prepared (forward original) cover
  | inr pair =>
      rcases pair with ⟨original, reversed⟩
      apply Cover.CutLift.ofCutPreimages cover (sortedReading (backward original reversed)) ⟨0, 1, by decide⟩
      · rw [sortedReading_backward_parent original reversed 0 (by decide) (by decide)]
        exact congrArg Gaussian.Basic.re (Cell.parameterization original).first
      · rw [sortedReading_backward_parent original reversed 1 (by decide) (by decide)]
        exact congrArg Gaussian.Basic.re (Cell.parameterization original).last
      · intro first last firstInside lastInside ordered
        rw [sortedReading_backward_parent original reversed first firstInside.1 firstInside.2,
          sortedReading_backward_parent original reversed last lastInside.1 lastInside.2]
        exact Parameterization.monotone (Cell.parameterization original)
          firstInside.1 firstInside.2 lastInside.1 lastInside.2 ordered
      · apply Cover.CutPreimages.ofCoverage
        intro time inside
        obtain ⟨parameter, lower, upper, reading⟩ :=
          (Cell.parameterization original).covers time inside.1 inside.2
        refine ⟨parameter, ⟨lower, upper⟩, ?_⟩
        rw [sortedReading_backward_parent original reversed parameter lower upper]
        exact congrArg Gaussian.Basic.re reading

/-- Complete original coverage transfers the same retained admission's curve domain to every physical parameter.

A forward or genuine reversed cell supplies an actual unit preimage. The
original program admission at that preimage gives the original curve's
nonzero denominator, without selecting an inverse or constructing a path.
-/
theorem curve_defined_on (cell : Oriented differential source target) (time : Rational)
    (inside : if isBackward cell then target.time ≤ time ∧ time ≤ source.time
      else source.time ≤ time ∧ time ≤ target.time) : curve.denominatorAt time ≠ 0 := by
  obtain ⟨parameter, lower, upper, original⟩ := covers cell time inside
  have defined := (admission cell 0 parameter lower upper).1
  rewrite [original] at defined
  exact defined

/-- The same original coverage and admission exclude zero at every physical parameter of either orientation.

Both physical endpoint conventions are those of the retained original
cell. The proof uses its actual preimage and original nonzero-point
certificate, rather than a proposed endpoint, source or winding value.
-/
theorem point_nonzero_on (cell : Oriented differential source target) (time : Rational)
    (inside : if isBackward cell then target.time ≤ time ∧ time ≤ source.time
      else source.time ≤ time ∧ time ≤ target.time) : curve.point time ≠ 0 := by
  obtain ⟨parameter, lower, upper, original⟩ := covers cell time inside
  have nonzero := (admission cell 0 parameter lower upper).2.1
  rewrite [original] at nonzero
  exact nonzero

/-- The physical endpoints are strictly ordered in the selected original orientation. -/
@[expose] def Strict (cell : Oriented differential source target) : Prop :=
  if isBackward cell then target.time < source.time else source.time < target.time

/-- Construct a strict original-cell restriction using a supplied original whole-interval clearance.

The clearance belongs to the same original polynomial pair and whole interval;
its restriction supplies the actual forward comparison or descending reversal.
-/
def restrictionEntryOfClearance {start stop parameter : Rational} (prepared : Turning.Prepared curve start stop)
    (whole : Winding.Comparison prepared.edge parameter)
    (clearance : Polynomial.Clearance.Pair.Basic.Certificate
      prepared.edge.realPart prepared.edge.imagPart whole.interval)
    (cell : Oriented prepared.differential source target) (strict : Strict cell)
    (sourceInside : whole.interval.Contains source.time) (targetInside : whole.interval.Contains target.time) :
    Branch.Mixed.Entry
      (prepared.edge.restrict source.time target.time) parameter := by
  cases cell with
  | inl cell =>
      exact .forward (Winding.Comparison.ofClearance
        (prepared.edge.restrict source.time target.time) whole.traversal.positive strict
        (clearance.restrict ⟨sourceInside.1, targetInside.2⟩))
  | inr reversed =>
      exact .descending (Winding.Reversal.ofClearance
        (prepared.edge.restrict source.time target.time) whole.traversal.positive strict
        (clearance.restrict ⟨targetInside.1, sourceInside.2⟩))

/-- Construct the actual signed winding entry for one strictly oriented original cell.

Both original endpoints must lie in the independently supplied whole scan's
retained interval. Its own positive clearance is restricted to the sorted
physical endpoints; no crossing count or branch equation is supplied.
-/
def restrictionEntry {start stop parameter : Rational} (prepared : Turning.Prepared curve start stop)
    (whole : Winding.Comparison prepared.edge parameter)
    (cell : Oriented prepared.differential source target) (strict : Strict cell)
    (sourceInside : whole.interval.Contains source.time) (targetInside : whole.interval.Contains target.time) :
    Branch.Mixed.Entry
      (prepared.edge.restrict source.time target.time) parameter :=
  restrictionEntryOfClearance prepared whole whole.retained_clearance cell strict sourceInside targetInside

/-- A forward occurrence selects the original restriction and the whole scan's restricted clearance. -/
theorem restrictionEntry_forward {start stop parameter : Rational} (prepared : Turning.Prepared curve start stop)
    (whole : Winding.Comparison prepared.edge parameter) (cell : Cell prepared.differential source target)
    (strict : source.time < target.time) (sourceInside : whole.interval.Contains source.time)
    (targetInside : whole.interval.Contains target.time) :
    restrictionEntry prepared whole (forward cell) strict sourceInside targetInside =
      .forward (Winding.Comparison.ofClearance (prepared.edge.restrict source.time target.time)
        whole.traversal.positive strict (whole.retained_clearance.restrict ⟨sourceInside.1, targetInside.2⟩)) :=
  (rfl)

/-- A backward occurrence selects its original descending restriction and the same sorted clearance. -/
theorem restrictionEntry_backward {start stop parameter : Rational} (prepared : Turning.Prepared curve start stop)
    (whole : Winding.Comparison prepared.edge parameter) (cell : Cell prepared.differential target source)
    (reversed : Reversal cell) (strict : target.time < source.time)
    (sourceInside : whole.interval.Contains source.time) (targetInside : whole.interval.Contains target.time) :
    restrictionEntry prepared whole (backward cell reversed) strict sourceInside targetInside =
      .descending (Winding.Reversal.ofClearance (prepared.edge.restrict source.time target.time)
        whole.traversal.positive strict (whole.retained_clearance.restrict ⟨targetInside.1, sourceInside.2⟩)) :=
  (rfl)

/-- The original selected map starts at the entry's original restriction endpoint. -/
theorem restrictionEntry_first {start stop : Rational} (prepared : Turning.Prepared curve start stop)
    (cell : Oriented prepared.differential source target) :
    (map cell).eval (Gaussian.Cast.Path.ofCoordinate 0) =
      Gaussian.Cast.Path.ofCoordinate (prepared.edge.restrict source.time target.time).start :=
  first cell

/-- The original selected map ends at the entry's original restriction endpoint. -/
theorem restrictionEntry_last {start stop : Rational} (prepared : Turning.Prepared curve start stop)
    (cell : Oriented prepared.differential source target) :
    (map cell).eval (Gaussian.Cast.Path.ofCoordinate 1) =
      Gaussian.Cast.Path.ofCoordinate (prepared.edge.restrict source.time target.time).stop :=
  last cell

/-- A stationary occurrence reads its own original physical parameter throughout its actual map.

The forward range or genuine reversal range bounds the real part at the
same endpoint, and the original map's realness supplies the imaginary part.
This applies to one occurrence without requiring its neighbors to be stationary.
-/
theorem stationary_map (cell : Oriented differential source target) (same : source.time = target.time)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (map cell).eval (Gaussian.Cast.Path.ofCoordinate time) = Gaussian.Cast.Path.ofCoordinate source.time := by
  have range : ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re = source.time := by
    cases cell with
    | inl forward =>
        have bounds := (Cell.parameterization forward).range time lower upper
        rw [← same] at bounds
        exact bounds.2.antisymm bounds.1
    | inr backward =>
        have bounds := Reversal.range backward.2 time lower upper
        rw [← same] at bounds
        exact bounds.2.antisymm bounds.1
  apply Gaussian.Basic.ext
  · exact range
  · exact real cell time lower upper

/-- Construct one original occurrence's restriction from one supplied whole-interval clearance.

The singleton uses the whole cover's original sample; a moving occurrence
uses its strict original forward or reversed restriction.
-/
def restrictionEntryWithClearance {start stop parameter : Rational} (prepared : Turning.Prepared curve start stop)
    (whole : Winding.Comparison prepared.edge parameter)
    (clearance : Polynomial.Clearance.Pair.Basic.Certificate
      prepared.edge.realPart prepared.edge.imagPart whole.interval)
    (cell : Oriented prepared.differential source target)
    (strict : source.time ≠ target.time → Strict cell)
    (sourceInside : whole.interval.Contains source.time) (targetInside : whole.interval.Contains target.time) :
    Branch.Mixed.Entry (prepared.edge.restrict source.time target.time) parameter := by
  by_cases same : source.time = target.time
  · rw [← same]
    exact Winding.Stationary.entry whole.traversal.positive whole clearance source.time sourceInside
  · exact restrictionEntryOfClearance prepared whole clearance cell (strict same) sourceInside targetInside

/-- Construct the restriction entry of one original occurrence, including a stationary occurrence.

A stationary occurrence uses the original whole cover's singleton sample and
clearance. Otherwise the supplied strict orientation selects the original
forward or reversed restriction. The original cell and its map remain the input.
-/
def restrictionEntryWithStationary {start stop parameter : Rational} (prepared : Turning.Prepared curve start stop)
    (whole : Winding.Comparison prepared.edge parameter)
    (cell : Oriented prepared.differential source target)
    (strict : source.time ≠ target.time → Strict cell)
    (sourceInside : whole.interval.Contains source.time) (targetInside : whole.interval.Contains target.time) :
    Branch.Mixed.Entry (prepared.edge.restrict source.time target.time) parameter :=
  restrictionEntryWithClearance prepared whole whole.retained_clearance cell strict sourceInside targetInside

/-- A moving occurrence selects the original strict oriented restriction entry. -/
theorem restrictionEntryWithStationary_moving {start stop parameter : Rational}
    (prepared : Turning.Prepared curve start stop) (whole : Winding.Comparison prepared.edge parameter)
    (cell : Oriented prepared.differential source target) (strict : source.time ≠ target.time → Strict cell)
    (sourceInside : whole.interval.Contains source.time) (targetInside : whole.interval.Contains target.time)
    (different : source.time ≠ target.time) :
    restrictionEntryWithStationary prepared whole cell strict sourceInside targetInside =
      restrictionEntry prepared whole cell (strict different) sourceInside targetInside := by
  unfold restrictionEntryWithStationary restrictionEntryWithClearance restrictionEntry
  split
  · rename_i same
    exact False.elim (different same)
  · rfl

/-- A stationary original occurrence contributes the actual singleton's zero crossings. -/
theorem restrictionEntryWithStationary_crossings {start stop parameter : Rational}
    (prepared : Turning.Prepared curve start stop) (whole : Winding.Comparison prepared.edge parameter)
    (cell : Oriented prepared.differential source target) (strict : source.time ≠ target.time → Strict cell)
    (sourceInside : whole.interval.Contains source.time) (targetInside : whole.interval.Contains target.time)
    (same : source.time = target.time) :
    (restrictionEntryWithStationary prepared whole cell strict sourceInside targetInside).crossings = 0 := by
  rcases source with ⟨sourceTime, sourceBranch⟩
  rcases target with ⟨targetTime, targetBranch⟩
  cases same
  unfold restrictionEntryWithStationary restrictionEntryWithClearance
  split
  · exact Winding.Stationary.crossings whole.traversal.positive whole whole.retained_clearance sourceTime sourceInside
  · rename_i different
    exact False.elim (different rfl)

end Oriented

end Cell

namespace Word

/-- The original dependent path with independently chosen forward or genuine reversed source-cell occurrences. -/
abbrev Oriented {curve : RationalCurve} (differential : Differential curve) :=
  Data.List.Path (Cell.Oriented differential) (fun source : BranchAt curve => curve.point source.time ≠ 0)

namespace Oriented

open Purelib.Integration.Path.Primitive (PrimitivePath primitiveDifference)

variable {curve : RationalCurve} {differential : Differential curve}

/-- Adopt every cell of an original forward word in its existing occurrence order.

The empty case retains its original nonzero witness. Each successor keeps
the original cell, including its physical map and primitive edge caches.
-/
@[expose] def forward : {source : BranchAt curve} → {targets : List (BranchAt curve)} →
    Word differential source targets → Oriented differential source targets
  | _, _, .nil source included => .nil source included
  | _, _, .cons cell tail => .cons (Cell.Oriented.forward cell) (forward tail)

/-- Read the terminal branch from the same original dependent path. -/
@[expose] def terminal {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets) : BranchAt curve := Data.List.Path.terminal word

/-- The adopted word has the same original terminal branch. -/
theorem forward_terminal : {source : BranchAt curve} → {targets : List (BranchAt curve)} →
    (word : Word differential source targets) → terminal (forward word) = Word.terminal word
  | _, _, .nil _ _ => rfl
  | _, _, .cons _ tail => forward_terminal tail

/-- Assemble the selected original primitive edges against one supplied terminal cache. -/
@[expose] def primitiveTo {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets) (finish : BranchAt curve) (same : terminal word = finish) :
    PrimitivePath (BranchAt.output source) (BranchAt.output finish) :=
  PrimitivePath.ofListPathTo BranchAt.output Cell.Oriented.primitive word finish same

/-- Read the terminal once and assemble the same selected original primitive edges in occurrence order. -/
@[expose] def primitive {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets) :
    PrimitivePath (BranchAt.output source) (BranchAt.output (terminal word)) :=
  PrimitivePath.ofListPath BranchAt.output Cell.Oriented.primitive word

/-- Read every actual physical map once in its original signed occurrence order. -/
@[expose] def maps {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets) : List RationalPolynomial :=
  Data.List.Path.readSteps Cell.Oriented.map word

/-- Read the chosen orientation of every original source occurrence without sorting endpoints. -/
@[expose] def orientations {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets) : List Bool :=
  Data.List.Path.readSteps Cell.Oriented.isBackward word

/-- Adoption preserves the original physical maps in their occurrence order. -/
theorem forward_maps : {source : BranchAt curve} → {targets : List (BranchAt curve)} →
    (word : Word differential source targets) → maps (forward word) = Word.maps word
  | _, _, .nil _ _ => rfl
  | _, _, .cons cell tail => congrArg (List.cons (Cell.map cell)) (forward_maps tail)

/-- Assembly of an adopted word retains the actual original primitive path. -/
theorem forward_primitiveTo : {source : BranchAt curve} → {targets : List (BranchAt curve)} →
    (word : Word differential source targets) → (finish : BranchAt curve) →
    (same : Word.terminal word = finish) →
    primitiveTo (forward word) finish ((forward_terminal word).trans same) = Word.primitiveTo word finish same
  | _, _, .nil _ _, _, same => by cases same; rfl
  | _, _, .cons cell tail, finish, same =>
      congrArg (PrimitivePath.cons (Cell.primitive cell)) (forward_primitiveTo tail finish same)

/-- Reuse a completed original integral cache on the adopted primitive path.

The original cache is transported along the path identity; its ordered
head observations, output and completed comparison are not recomputed.
-/
def forwardIntegral {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Word differential source targets) (finish : BranchAt curve) (same : Word.terminal word = finish)
    (actual : PrimitivePath.Integral (Word.primitiveTo word finish same)) :
    PrimitivePath.Integral (primitiveTo (forward word) finish ((forward_terminal word).trans same)) :=
  (forward_primitiveTo word finish same).symm ▸ actual

/-- The adopted integral reads the same original cached output. -/
theorem forwardIntegral_output {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Word differential source targets) (finish : BranchAt curve) (same : Word.terminal word = finish)
    (actual : PrimitivePath.Integral (Word.primitiveTo word finish same)) :
    (forwardIntegral word finish same actual).output = actual.output := by
  have transport {start finish : CoherentNamed} {left right : PrimitivePath start finish}
      (equal : left = right) (cache : PrimitivePath.Integral right) :
      (equal.symm ▸ cache).output = cache.output := by
    cases equal
    rfl
  exact transport (forward_primitiveTo word finish same) actual

/-- The adopted integral reads the same original ordered head cache. -/
theorem forwardIntegral_heads {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Word differential source targets) (finish : BranchAt curve) (same : Word.terminal word = finish)
    (actual : PrimitivePath.Integral (Word.primitiveTo word finish same)) :
    (forwardIntegral word finish same actual).heads = actual.heads := by
  have transport {start finish : CoherentNamed} {left right : PrimitivePath start finish}
      (equal : left = right) (cache : PrimitivePath.Integral right) :
      (equal.symm ▸ cache).heads = cache.heads := by
    cases equal
    rfl
  exact transport (forward_primitiveTo word finish same) actual

/-- The assembler preserves all actual selected original programs and their signed order. -/
theorem primitiveTo_programs {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets) (finish : BranchAt curve) (same : terminal word = finish) :
    (primitiveTo word finish same).programs =
      Data.List.Path.readSteps (fun cell => (Cell.Oriented.primitive cell).program) word :=
  PrimitivePath.ofListPathTo_programs BranchAt.output Cell.Oriented.primitive word finish same

/-- Every selected original program retains genuine whole-cell differential admission on its actual signed map. -/
theorem admission : {source : BranchAt curve} → {targets : List (BranchAt curve)} →
    (word : Oriented differential source targets) → (finish : BranchAt curve) →
      (same : terminal word = finish) →
      List.Forall₂ (Admission differential) (primitiveTo word finish same).programs (maps word)
  | _, _, .nil _ _, _, same => by cases same; exact .nil
  | _, _, .cons cell tail, finish, same => .cons (Cell.Oriented.admission cell) (admission tail finish same)

/-- A supplied original assembled path retains those exact per-occurrence source admissions.

Only the literal original assembly equation is transported. The actual
path is not assembled or scanned by this proof-only adopter.
-/
theorem admission_of_path {source finish : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets) (same : terminal word = finish)
    (path : PrimitivePath (BranchAt.output source) (BranchAt.output finish))
    (original : path = primitiveTo word finish same) :
    List.Forall₂ (Admission differential) path.programs (maps word) :=
  original.symm ▸ admission word finish same

/-- Adopt a completed actual FTC cache for the same original signed source path.

The two equations certify the supplied original path and its completed
cache. The result reads that cache's original output and endpoint
comparison; no fold, source program or FTC is recomputed.
-/
def endpointOfIntegral {source finish : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets) (same : terminal word = finish)
    (path : PrimitivePath (BranchAt.output source) (BranchAt.output finish))
    (_pathOriginal : path = primitiveTo word finish same) (actual : PrimitivePath.Integral path)
    (_cacheOriginal : actual = path.prepareIntegral) :
    Equivalence.NamedEquivalent actual.output.name
      (primitiveDifference (BranchAt.output source) (BranchAt.output finish)).name := actual.comparison

open Purelib.Integration.Partition renaming Interval → EndpointInterval

/-- The actual physical endpoints of each original ordered word occurrence. -/
@[expose] def restrictionInterval {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets) (index : Fin targets.length) : EndpointInterval :=
  ⟨(word.sourceIndex index).time, (word.targetIndex index).time⟩

/-- The original occurrence endpoints form a chain from the word's source to its terminal. -/
theorem restrictionInterval_chain {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets) :
    EndpointInterval.Chain source.time (terminal word).time (word.positions.map (restrictionInterval word)) := by
  let read : ∀ {first last : BranchAt curve}, Cell.Oriented differential first last → EndpointInterval :=
    fun {first} {last} _ => ⟨first.time, last.time⟩
  have ordered : word.positions.map (restrictionInterval word) = word.readSteps read :=
    word.map_positions read
  rw [ordered]
  clear ordered
  induction word with
  | nil => exact .nil _
  | cons head tail ih => exact .cons ih

/-- Build one restriction entry for every original indexed occurrence.

The original word supplies its selected maps, endpoints and order. Each
nonstationary occurrence supplies strict orientation; the independent whole
comparison supplies its own retained clearance and singleton samples.
-/
def restrictionEntries {source : BranchAt curve} {targets : List (BranchAt curve)}
    {start stop parameter : Rational} (prepared : Turning.Prepared curve start stop)
    (whole : Winding.Comparison prepared.edge parameter)
    (word : Oriented prepared.differential source targets)
    (strict : ∀ index, (word.sourceIndex index).time ≠ (word.targetIndex index).time →
      Cell.Oriented.Strict (word.step index))
    (sourceInside : ∀ index, whole.interval.Contains (word.sourceIndex index).time)
    (targetInside : ∀ index, whole.interval.Contains (word.targetIndex index).time)
    (index : Fin targets.length) :
    Branch.Mixed.Entry (prepared.edge.restrict (restrictionInterval word index).start
      (restrictionInterval word index).finish) parameter :=
  Cell.Oriented.restrictionEntryWithStationary prepared whole (word.step index) (strict index)
    (sourceInside index) (targetInside index)

/-- A stationary word occurrence has the actual singleton entry's zero crossing count. -/
theorem restrictionEntries_stationary {source : BranchAt curve} {targets : List (BranchAt curve)}
    {start stop parameter : Rational} (prepared : Turning.Prepared curve start stop)
    (whole : Winding.Comparison prepared.edge parameter)
    (word : Oriented prepared.differential source targets)
    (strict : ∀ index, (word.sourceIndex index).time ≠ (word.targetIndex index).time →
      Cell.Oriented.Strict (word.step index))
    (sourceInside : ∀ index, whole.interval.Contains (word.sourceIndex index).time)
    (targetInside : ∀ index, whole.interval.Contains (word.targetIndex index).time)
    (index : Fin targets.length) (same : (word.sourceIndex index).time = (word.targetIndex index).time) :
    (restrictionEntries prepared whole word strict sourceInside targetInside index).crossings = 0 :=
  Cell.Oriented.restrictionEntryWithStationary_crossings prepared whole (word.step index) (strict index)
    (sourceInside index) (targetInside index) same

set_option genInjectivity false in
/-- Retained original word and its materialized restriction entries.

The original curve, preparation, comparison and word remain available with
identity certificates. One retained clearance pays every stored occurrence;
each entry's certificate identifies the exact clearance-backed construction.
-/
structure RestrictionBank {source : BranchAt curve} {targets : List (BranchAt curve)}
    {start stop parameter : Rational} (prepared : Turning.Prepared curve start stop)
    (whole : Winding.Comparison prepared.edge parameter)
    (word : Oriented prepared.differential source targets)
    (strict : ∀ index, (word.sourceIndex index).time ≠ (word.targetIndex index).time →
      Cell.Oriented.Strict (word.step index))
    (sourceInside : ∀ index, whole.interval.Contains (word.sourceIndex index).time)
    (targetInside : ∀ index, whole.interval.Contains (word.targetIndex index).time) where
  /-- The actual original curve. -/
  originalCurve : {value : RationalCurve // value = curve}
  /-- The actual original edge preparation. -/
  originalPreparation : {value : Turning.Prepared curve start stop // value = prepared}
  /-- The independently supplied whole comparison and its cached samples. -/
  originalWhole : {value : Winding.Comparison prepared.edge parameter // value = whole}
  /-- The actual original word, including its maps and occurrences. -/
  originalWord : {value : Oriented prepared.differential source targets // value = word}
  /-- The original comparison's clearance, computed once. -/
  clearance : {value : Polynomial.Clearance.Pair.Basic.Certificate
    prepared.edge.realPart prepared.edge.imagPart whole.interval // value = whole.retained_clearance}
  /-- Materialized entries indexed by their original occurrences. -/
  entries : Data.Vector.DependentVector (fun index : Fin targets.length =>
    Branch.Mixed.Entry (prepared.edge.restrict (restrictionInterval word index).start
      (restrictionInterval word index).finish) parameter)
  /-- Every stored entry is built from the same retained clearance and original cell. -/
  entries_original : ∀ index, entries.get index =
    Cell.Oriented.restrictionEntryWithClearance prepared whole clearance.val (word.step index) (strict index)
      (sourceInside index) (targetInside index)

constructive_injectivity RestrictionBank

/-- Materialize every original occurrence once using a single retained whole clearance. -/
def restrictionBank {source : BranchAt curve} {targets : List (BranchAt curve)}
    {start stop parameter : Rational} (prepared : Turning.Prepared curve start stop)
    (whole : Winding.Comparison prepared.edge parameter)
    (word : Oriented prepared.differential source targets)
    (strict : ∀ index, (word.sourceIndex index).time ≠ (word.targetIndex index).time →
      Cell.Oriented.Strict (word.step index))
    (sourceInside : ∀ index, whole.interval.Contains (word.sourceIndex index).time)
    (targetInside : ∀ index, whole.interval.Contains (word.targetIndex index).time) :
    RestrictionBank prepared whole word strict sourceInside targetInside :=
  let clearance := whole.retained_clearance
  let entry := fun index => Cell.Oriented.restrictionEntryWithClearance prepared whole clearance
    (word.step index) (strict index) (sourceInside index) (targetInside index)
  ⟨⟨curve, rfl⟩, ⟨prepared, rfl⟩, ⟨whole, rfl⟩, ⟨word, rfl⟩, ⟨clearance, rfl⟩,
    Data.Vector.DependentVector.ofFn entry, Data.Vector.DependentVector.ofFn_get entry⟩

/-- Lookup returns the same original occurrence entry without rerunning its producer. -/
theorem RestrictionBank.entry_eq {source : BranchAt curve} {targets : List (BranchAt curve)}
    {start stop parameter : Rational} {prepared : Turning.Prepared curve start stop}
    {whole : Winding.Comparison prepared.edge parameter}
    {word : Oriented prepared.differential source targets}
    {strict : ∀ index, (word.sourceIndex index).time ≠ (word.targetIndex index).time →
      Cell.Oriented.Strict (word.step index)}
    {sourceInside : ∀ index, whole.interval.Contains (word.sourceIndex index).time}
    {targetInside : ∀ index, whole.interval.Contains (word.targetIndex index).time}
    (bank : RestrictionBank prepared whole word strict sourceInside targetInside) (index : Fin targets.length) :
    bank.entries.get index = restrictionEntries prepared whole word strict sourceInside targetInside index := by
  rw [bank.entries_original index, bank.clearance.property]
  rfl

/-- The retained entries themselves recover the independent whole crossing count. -/
theorem RestrictionBank.crossings {source : BranchAt curve} {targets : List (BranchAt curve)}
    {start stop parameter : Rational} {prepared : Turning.Prepared curve start stop}
    {whole : Winding.Comparison prepared.edge parameter}
    {word : Oriented prepared.differential source targets}
    {strict : ∀ index, (word.sourceIndex index).time ≠ (word.targetIndex index).time →
      Cell.Oriented.Strict (word.step index)}
    {sourceInside : ∀ index, whole.interval.Contains (word.sourceIndex index).time}
    {targetInside : ∀ index, whole.interval.Contains (word.targetIndex index).time}
    (bank : RestrictionBank prepared whole word strict sourceInside targetInside)
    (chain : EndpointInterval.Chain prepared.edge.start prepared.edge.stop
      (word.positions.map (restrictionInterval word))) :
    (word.positions.map (fun index => (bank.entries.get index).crossings)).foldl Int.add 0 =
      whole.traversal.crossings :=
  Branch.Mixed.restrictions_crossings whole _ bank.entries.get word.positions chain

/-- A sequential branch over the stored entries reaches the independent whole winding. -/
theorem RestrictionBank.final_winding {source : BranchAt curve} {targets : List (BranchAt curve)}
    {start stop parameter : Rational} {prepared : Turning.Prepared curve start stop}
    {whole : Winding.Comparison prepared.edge parameter}
    {word : Oriented prepared.differential source targets}
    {strict : ∀ index, (word.sourceIndex index).time ≠ (word.targetIndex index).time →
      Cell.Oriented.Strict (word.step index)}
    {sourceInside : ∀ index, whole.interval.Contains (word.sourceIndex index).time}
    {targetInside : ∀ index, whole.interval.Contains (word.targetIndex index).time}
    (bank : RestrictionBank prepared whole word strict sourceInside targetInside)
    {initial : Geometry.Rational.Plane.Turn.Lifted parameter}
    (branches : Branch.Mixed.Sequential bank.entries.get word.positions initial)
    (chain : EndpointInterval.Chain prepared.edge.start prepared.edge.stop
      (word.positions.map (restrictionInterval word))) :
    branches.final.winding = initial.winding + whole.traversal.crossings :=
  branches.final_winding_restrictions whole _ _ chain

/-- The ordered original restriction entries recover the independent whole scan's crossing count. -/
theorem restriction_crossings {source : BranchAt curve} {targets : List (BranchAt curve)}
    {start stop parameter : Rational} (prepared : Turning.Prepared curve start stop)
    (whole : Winding.Comparison prepared.edge parameter)
    (word : Oriented prepared.differential source targets)
    (strict : ∀ index, (word.sourceIndex index).time ≠ (word.targetIndex index).time →
      Cell.Oriented.Strict (word.step index))
    (sourceInside : ∀ index, whole.interval.Contains (word.sourceIndex index).time)
    (targetInside : ∀ index, whole.interval.Contains (word.targetIndex index).time)
    (chain : EndpointInterval.Chain prepared.edge.start prepared.edge.stop
      (word.positions.map (restrictionInterval word))) :
    (word.positions.map (fun index =>
      (restrictionEntries prepared whole word strict sourceInside targetInside index).crossings)).foldl Int.add 0 =
        whole.traversal.crossings :=
  Branch.Mixed.restrictions_crossings whole _ (restrictionEntries prepared whole word strict sourceInside targetInside)
    word.positions chain

/-- A retained sequential branch over the original occurrence entries reaches the whole scan's winding. -/
theorem restriction_final_winding {source : BranchAt curve} {targets : List (BranchAt curve)}
    {start stop parameter : Rational} (prepared : Turning.Prepared curve start stop)
    (whole : Winding.Comparison prepared.edge parameter)
    (word : Oriented prepared.differential source targets)
    (strict : ∀ index, (word.sourceIndex index).time ≠ (word.targetIndex index).time →
      Cell.Oriented.Strict (word.step index))
    (sourceInside : ∀ index, whole.interval.Contains (word.sourceIndex index).time)
    (targetInside : ∀ index, whole.interval.Contains (word.targetIndex index).time)
    {initial : Geometry.Rational.Plane.Turn.Lifted parameter}
    (branches : Branch.Mixed.Sequential (restrictionEntries prepared whole word strict sourceInside targetInside)
      word.positions initial)
    (chain : EndpointInterval.Chain prepared.edge.start prepared.edge.stop
      (word.positions.map (restrictionInterval word))) :
    branches.final.winding = initial.winding + whole.traversal.crossings :=
  branches.final_winding_restrictions whole _ _ chain

end Oriented

end Word

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm

end
