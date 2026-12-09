module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.Target
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFaceCoverageRadialMass
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Fin.Balanced
import Purelib.Data.List.OfFn.Basic
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field

/-! # The original signed curvature regrouped on the same global overlay child IDs -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank

open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_congr sumFin_ite_eq sumFin_mul_right sumFin_neg sumFin_sub sumFin_swap sumFin_zero
    sumListBalanced sumListBalanced_eq)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_mul_direct abs_of_nonnegative)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (Stage)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Polygon.Stokes (Triangulation)

variable {box : Box} {nextInput : SectionInput box} {equation : Sparse Rational 3}
  {vertices faces : Nat} {owner : Triangulation vertices faces} {positions : Fin vertices → Vector3 Rational}
  {stage : Stage owner positions} {next : Prepared nextInput equation}
  {images : TargetImages stage next} {target : TargetBank images} {ready : ∀ child, target.Located child}
  {spatial extra : Nat} {quarter : QuarterPeriod.Quadrature}

/-- Original face mass receipts in the supplied geometric cover's order.

Every result keeps the complete native cell bank and any original
unconserved cell occurrence. All original face indices and the
already checked overlay child selections remain fixed.
-/
public abbrev RadialMassBank (covers : target.CoverBank ready)
    (covered : ∀ face, covers.Covered face) (original : CurvatureReading next spatial extra quarter) :=
  DependentVector fun face : Fin next.flat.faceCount =>
    (mass : (covers.read face (covered face)).coverage.RadialMass (original.faces.get face).2) ×
      Check mass.Conserved

/-- Read all native mass receipts from the unchanged original faces and their exact target covers. -/
public def inspectRadialMasses (covers : target.CoverBank ready)
    (covered : ∀ face, covers.Covered face) (original : CurvatureReading next spatial extra quarter) :
    RadialMassBank covers covered original :=
  DependentVector.ofFn fun face =>
    (covers.read face (covered face)).coverage.inspectRadialMass (original.faces.get face).2

namespace RadialMassBank

variable {covers : target.CoverBank ready} {covered : ∀ face, covers.Covered face}
  {original : CurvatureReading next spatial extra quarter}

/-- The stored result certified each native cell of this original face. -/
@[expose] public def Paid (bank : RadialMassBank covers covered original) (face : Fin next.flat.faceCount) : Prop :=
  match (bank.get face).2 with
  | .valid _ => True
  | .invalid _ _ => False

/-- The original retained success or failed cell decides its face's mass payment. -/
public instance paidDecidable (bank : RadialMassBank covers covered original) (face : Fin next.flat.faceCount) :
    Decidable (bank.Paid face) := by
  unfold Paid
  split <;> infer_instance

/-- Check all stored native face receipts, preserving the first original face with an unresolved cell. -/
public def verify (bank : RadialMassBank covers covered original) : Check bank.Paid :=
  Check.check bank.Paid

/-- A paid face retains the actual exact conservation proof at each of its original cells. -/
public theorem conserved (bank : RadialMassBank covers covered original) (face : Fin next.flat.faceCount)
    (paid : bank.Paid face) : ∀ slot, (bank.get face).1.Conserved slot := by
  unfold Paid at paid
  match accepted : (bank.get face).2 with
  | .valid good => exact good
  | .invalid slot failure =>
    rw [accepted] at paid
    exact False.elim paid

/-- Read the native signed quarter contribution assigned to one actual global overlay child.

The buckets reuse each original face's checked local-to-global child
list. The original signed area and all original quarter factors are
preserved by the exact face mass bank.
-/
public def childQuarter (bank : RadialMassBank covers covered original) (child : Fin stage.faceCount) : Rational :=
  sumFin fun face : Fin next.flat.faceCount =>
    let selection := (covers.get face).1
    sumFin fun index : Fin selection.val.length =>
      if child = selection.val.get index then (bank.get face).1.ownerQuarter index else 0

/-- A global child reads the original quarter contribution from its unique retained target-face occurrence. -/
public theorem childQuarter_eq_ownerQuarter (bank : RadialMassBank covers covered original)
    (child : Fin stage.faceCount) :
    bank.childQuarter child = (bank.get (target.get child).1.index).1.ownerQuarter
      (covers.childOccurrence child).val := by
  let face := (target.get child).1.index
  let occurrence := covers.childOccurrence child
  unfold childQuarter
  calc
    _ = sumFin (fun candidate => if candidate = face then (bank.get face).1.ownerQuarter occurrence.val else 0) := by
      apply sumFin_congr
      intro candidate
      by_cases same : candidate = face
      · subst candidate
        rw [ite_eq_left rfl]
        let selection := (covers.get face).1
        calc
          _ = sumFin (fun slot : Fin selection.val.length =>
              if slot = occurrence.val then (bank.get face).1.ownerQuarter slot else 0) := by
            apply sumFin_congr
            intro slot
            by_cases found : slot = occurrence.val
            · subst slot
              rw [ite_eq_left rfl, ite_eq_left occurrence.property.symm]
            · have different : child ≠ selection.val.get slot := fun equal =>
                found (selection.get_injective (equal.symm.trans occurrence.property.symm))
              rw [ite_eq_right different, ite_eq_right found]
          _ = _ := sumFin_ite_eq occurrence.val _
      · rw [ite_eq_right same]
        let selection := (covers.get candidate).1
        calc
          _ = sumFin (fun _ : Fin selection.val.length => (0 : Rational)) := by
            apply sumFin_congr
            intro slot
            apply ite_eq_right
            intro equal
            have original := selection.face_eq slot
            have targetFace := congrArg (fun index => (target.get index).1.index) equal
            exact same (targetFace.trans original).symm
          _ = _ := sumFin_zero
    _ = _ := sumFin_ite_eq face (fun _ => (bank.get face).1.ownerQuarter occurrence.val)

/-- The global child sum knows the exact once-counted signed sum of all original local ownership entries. -/
public theorem sum_childQuarter (bank : RadialMassBank covers covered original) :
    sumFin bank.childQuarter =
      sumFin (fun face : Fin next.flat.faceCount => sumFin (bank.get face).1.ownerQuarter) := by
  unfold childQuarter
  rw [sumFin_swap]
  apply sumFin_congr
  intro face
  dsimp only
  rw [sumFin_swap]
  exact sumFin_congr fun index => sumFin_ite_eq ((covers.get face).1.val.get index)
    (fun _ => (bank.get face).1.ownerQuarter index)

/-- Sum the signed global child readout in its unchanged original full-turn units. -/
public def value (bank : RadialMassBank covers covered original) : Rational :=
  sumFin bank.childQuarter / quarter.fullTurnDenominator

/-- Every successful face receipt recovers the original whole-mesh signed curvature reading. -/
public theorem value_eq_original (bank : RadialMassBank covers covered original)
    (paid : ∀ face, bank.Paid face) : bank.value = original.value := by
  unfold value
  rw [bank.sum_childQuarter, original.value_eq]
  let read := fun face : Fin next.flat.faceCount => sumFin (bank.get face).1.ownerQuarter
  calc
    _ = sumFin (fun face => read face / quarter.fullTurnDenominator) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      exact (sumFin_mul_right read quarter.fullTurnDenominator⁻¹).symm
    _ = _ := sumFin_congr fun face =>
      ((bank.get face).1.value_eq_ownerQuarter).symm.trans
        ((bank.get face).1.value_eq_original (bank.conserved face (paid face)))

variable {otherInput : SectionInput box} {other : Prepared otherInput equation}
  {otherImages : TargetImages stage other} {otherTarget : TargetBank otherImages}
  {otherReady : ∀ child, otherTarget.Located child} {otherCovers : otherTarget.CoverBank otherReady}
  {otherCovered : ∀ face, otherCovers.Covered face} {otherSpatial otherExtra : Nat}
  {otherReading : CurvatureReading other otherSpatial otherExtra quarter}

/-- The checked actual child differences pay the whole original readings in their shared full-turn units.

Both native mass banks keep their own original face and cell owners.
The sum runs over the one common stage, so neither side introduces or
forgets a signed contribution.
-/
public theorem readings_sub_le (firstBank : RadialMassBank covers covered original)
    (lastBank : RadialMassBank otherCovers otherCovered otherReading)
    (firstPaid : ∀ face, firstBank.Paid face) (lastPaid : ∀ face, lastBank.Paid face)
    (fees : Fin stage.faceCount → Rational)
    (localPaid : ∀ child, Fraction.abs (lastBank.childQuarter child - firstBank.childQuarter child) ≤ fees child) :
    Fraction.abs (otherReading.value - original.value) ≤ sumFin fees / quarter.fullTurnDenominator := by
  let difference (child : Fin stage.faceCount) := lastBank.childQuarter child - firstBank.childQuarter child
  let scale := quarter.fullTurnDenominator
  have upper : sumFin difference ≤ sumFin fees := sumFin_le fun child =>
    (Basic.le_max_left _ _).trans (localPaid child)
  have lower : sumFin (fun child => -difference child) ≤ sumFin fees := sumFin_le fun child =>
    (Basic.le_max_right _ _).trans (localPaid child)
  rw [sumFin_neg] at lower
  have bound : Fraction.abs (sumFin difference) ≤ sumFin fees := Basic.max_le upper lower
  have scalePositive : 0 < scale := (by decide +kernel : (0 : Rational) < 4).trans_le
    quarter.four_le_fullTurnDenominator
  have inverse : 0 ≤ scale⁻¹ := (Field.inv_pos_direct scalePositive).le
  rw [← firstBank.value_eq_original firstPaid, ← lastBank.value_eq_original lastPaid]
  change Fraction.abs (sumFin lastBank.childQuarter / scale - sumFin firstBank.childQuarter / scale) ≤ _
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct, ← sub_mul, ← sumFin_sub,
    abs_mul_direct, abs_of_nonnegative inverse, Fraction.Field.div_eq_mul_inv_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct bound inverse

/-- Extract the scalar fees from a dependent payment vector in one linear pass. -/
private def extractFees : {n : Nat} → {P : Fin n → Rational → Prop} →
    DependentVector (fun i : Fin n => {fee : Rational // P i fee}) → List Rational
  | 0, _, .nil => []
  | _ + 1, _, .cons head tail => head.val :: extractFees tail

/-- Linear fee extraction preserves the exact `List.ofFn` order. -/
private theorem extractFees_eq : {n : Nat} → {P : Fin n → Rational → Prop} →
    (vec : DependentVector (fun i : Fin n => {fee : Rational // P i fee})) →
    extractFees vec = List.ofFn (fun i => (vec.get i).val)
  | 0, _, .nil => by rw [List.ofFn_zero]; rfl
  | _ + 1, _, .cons head tail => by
      rw [Purelib.Data.List.OfFn.Basic.ofFn_succ]
      exact congrArg (head.val :: ·) (extractFees_eq tail)

/-- Materialize one certified allowance per original global child and normalize their signed difference.

The stored child bounds already refer to the two actual native
contributions at that common index. The returned scalar is the exact
fold of those retained allowances in full-turn units.
-/
public def readingsGap (firstBank : RadialMassBank covers covered original)
    (lastBank : RadialMassBank otherCovers otherCovered otherReading)
    (firstPaid : ∀ face, firstBank.Paid face) (lastPaid : ∀ face, lastBank.Paid face)
    (childPayments : DependentVector fun child : Fin stage.faceCount =>
      {fee : Rational // Fraction.abs (lastBank.childQuarter child - firstBank.childQuarter child) ≤ fee}) :
    {fee : Rational // Fraction.abs (otherReading.value - original.value) ≤ fee} :=
  ⟨sumListBalanced (extractFees childPayments) / quarter.fullTurnDenominator, by
    rw [sumListBalanced_eq, extractFees_eq]
    exact readings_sub_le firstBank lastBank firstPaid lastPaid _ (fun child => (childPayments.get child).property)⟩

end RadialMassBank

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank
