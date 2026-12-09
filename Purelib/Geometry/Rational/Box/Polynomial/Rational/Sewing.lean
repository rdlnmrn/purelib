module

import Purelib.RationalFunctions.Curve.Differential.Reversal

public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Tactic.Ring

public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
public import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Data.List.OfFn.Basic
public import Purelib.Data.Vector.Dependent
public import Purelib.Geometry.Plane.RationalForm.Curve
public import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Integration.Program.Comparison
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Permutation
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Ordered sums of retained rational-box Stokes comparisons

Each original local comparison retains its actual area and four-side outputs.
Structural finite assembly shares the resulting tail observations and appends
only the original ordered side occurrences. No integration balance is input.
-/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.SourceComparison

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Geometry.Plane
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Data.Vector (DependentVector)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

/-- Retain one actual local area/boundary comparison at each original program-bank index. -/
abbrev Bank {count : Nat} (areas : VectorData CachedProgram count)
    (programs : VectorData (VectorData RefinementProgram 4) count) :=
  DependentVector (fun index => SourceComparison (areas.get index) (programs.get index))

namespace Bank

/-- The retained local area observations read the same original ordered area-program output word.

The structural finite proof uses each original local comparison's area
identity. The right side is erased provenance only; no program output or
aggregate is constructed by this readback theorem.
-/
theorem area_word_eq {count : Nat} {areas : VectorData CachedProgram count}
    {programs : VectorData (VectorData RefinementProgram 4) count} (locals : Bank areas programs) :
    ∀ indices : List (Fin count),
    Coherent.Additive.Sum.sumList (indices.map (fun index => (locals.get index).area)) =
      Coherent.Additive.Sum.sumList (indices.map (fun index => (areas.get index).output))
  | [] => rfl
  | index :: remaining =>
      congrArg₂ CoherentNamed.add (Family.SourceComparison.area_eq (locals.get index))
        (area_word_eq locals remaining)

end Bank

set_option genInjectivity false in
/-- The sum cache retains both actual aggregate observations and their original ordered-fold equations. -/
structure SumComparison {count : Nat} {areas : VectorData CachedProgram count}
    {programs : VectorData (VectorData RefinementProgram 4) count}
    (locals : Bank areas programs) (indices : List (Fin count)) where
  /-- Read the retained aggregate area observation without expanding the dependent sum cache. -/
  area : CoherentNamed
  /-- Read the retained aggregate side observation without expanding the dependent sum cache. -/
  sides : CoherentNamed
  /-- Read the retained operational comparison between the actual supplied aggregate observations. -/
  comparison : Equivalence.NamedEquivalent area.name sides.name
  /-- Read the actual original local area-word equation without unfolding the retained sum construction. -/
  area_eq : area = Coherent.Additive.Sum.sumList (indices.map (fun index => (locals.get index).area))
  /-- Read the actual original flattened boundary-program fold equation. -/
  sides_eq : sides = RefinementProgram.outputSum (indices.flatMap (fun index => sidePrograms (programs.get index)))

namespace SumComparison

/-- Adopt supplied area and boundary aggregates with their actual original local-word equations.

The comparison is independently derived from genuine local source laws.
Both retained observations are returned directly; this constructor does not
rebuild local programs, outputs or either aggregate fold.
-/
def ofOutputs {count : Nat} {areas : VectorData CachedProgram count}
    {programs : VectorData (VectorData RefinementProgram 4) count}
    {locals : Bank areas programs} {indices : List (Fin count)} (area sides : CoherentNamed)
    (area_eq : area = Coherent.Additive.Sum.sumList (indices.map (fun index => (locals.get index).area)))
    (sides_eq : sides = RefinementProgram.outputSum (indices.flatMap (fun index => sidePrograms (programs.get index))))
    (comparison : Equivalence.NamedEquivalent area.name sides.name) : SumComparison locals indices :=
  ⟨area, sides, comparison, area_eq, sides_eq⟩

/-- The original-word adopter returns both supplied aggregate observations unchanged. -/
theorem ofOutputs_outputs {count : Nat} {areas : VectorData CachedProgram count}
    {programs : VectorData (VectorData RefinementProgram 4) count}
    {locals : Bank areas programs} {indices : List (Fin count)} (area sides : CoherentNamed)
    (area_eq : area = Coherent.Additive.Sum.sumList (indices.map (fun index => (locals.get index).area)))
    (sides_eq : sides = RefinementProgram.outputSum (indices.flatMap (fun index => sidePrograms (programs.get index))))
    (comparison : Equivalence.NamedEquivalent area.name sides.name) :
    (ofOutputs area sides area_eq sides_eq comparison).area = area ∧
      (ofOutputs area sides area_eq sides_eq comparison).sides = sides := ⟨rfl, rfl⟩

end SumComparison

/-- Add genuine local Stokes comparisons in the supplied original occurrence order.

The original local cache vector is read directly. Each recursive tail returns
both actual aggregate outputs once; the head adopts those same tail caches.
Only a new joined boundary fold and its proper-prefix observations are built.
-/
def sum {count : Nat} {areas : VectorData CachedProgram count}
    {programs : VectorData (VectorData RefinementProgram 4) count}
    (locals : Bank areas programs) : (indices : List (Fin count)) → SumComparison locals indices
  | [] =>
      let zero := CoherentNamed.Coherence.exact 0
      ⟨zero, zero, Equivalence.NamedEquivalent.refl zero.name, rfl, rfl⟩
  | index :: remaining =>
      let retained := sum locals remaining
      let head := locals.get index
      let area := CoherentNamed.add head.area retained.area
      let joined := RefinementProgram.outputSum_append_ofOutputs (sidePrograms (programs.get index))
        (remaining.flatMap (fun index => sidePrograms (programs.get index)))
        head.sides retained.sides head.sides_eq retained.sides_eq
      let comparison := (Congruence.coherentAdd_respects head.area head.sides retained.area retained.sides
        head.comparison retained.comparison).trans joined.2.val.symm
      ⟨area, joined.1, comparison,
        congrArg (CoherentNamed.add head.area) retained.area_eq, joined.2.property⟩

/-- Read an original four-side source bank at one bounded cell/side occurrence. -/
@[expose] def occurrenceProgram {count : Nat} (programs : VectorData (VectorData RefinementProgram 4) count)
    (occurrence : Fin count × Fin 4) : RefinementProgram := (programs.get occurrence.1).get occurrence.2

/-- Enumerate the four original sides of every supplied quadrilateral occurrence in its retained order. -/
@[expose] def occurrences {vertexCount count : Nat} (_cells : VectorData (IndexedQuadrilateral vertexCount) count)
    (indices : List (Fin count)) : List (Fin count × Fin 4) :=
  indices.flatMap (fun index => [(index, 0), (index, 1), (index, 2), (index, 3)])

/-- Reading the enumerated original occurrences gives exactly the original flattened four-side program words. -/
theorem occurrences_programs {vertexCount count : Nat} (cells : VectorData (IndexedQuadrilateral vertexCount) count)
    (programs : VectorData (VectorData RefinementProgram 4) count) : ∀ indices,
    (occurrences cells indices).map (occurrenceProgram programs) =
      indices.flatMap (fun index => sidePrograms (programs.get index))
  | [] => rfl
  | index :: remaining =>
      congrArg (fun tail => (programs.get index).get 0 :: (programs.get index).get 1 ::
        (programs.get index).get 2 :: (programs.get index).get 3 :: tail)
        (occurrences_programs cells programs remaining)

/-- Retain the original genuine differential at every original rational side-curve occurrence. -/
abbrev Differentials {count : Nat} (curves : VectorData (VectorData RationalCurve 4) count) :=
  DependentVector (fun cell => DependentVector (fun side => ((curves.get cell).get side).Differential))

/-- Actual opposite sides retain original endpoint-edge incidence, point reversal and genuine tangent negation. -/
abbrev Opposite {vertexCount count : Nat} (cells : VectorData (IndexedQuadrilateral vertexCount) count)
    (curves : VectorData (VectorData RationalCurve 4) count) (differentials : Differentials curves)
    (pair : (Fin count × Fin 4) × (Fin count × Fin 4)) : Prop :=
  ((cells.get pair.2.1).boundaryEdge pair.2.2) = ((cells.get pair.1.1).boundaryEdge pair.1.2).reverse ∧
    ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      ((curves.get pair.2.1).get pair.2.2).point time =
        ((curves.get pair.1.1).get pair.1.2).point (1 - time) ∧
      (((differentials.get pair.2.1).get pair.2.2).tangent time) =
        -(((differentials.get pair.1.1).get pair.1.2).tangent (1 - time))

/-- True whole-edge reversed positions and domains determine the same original opposite tangents.

The supplied curves and differential caches remain the original occurrences. Finite polynomial
extensionality and formal differentiation derive the signed tangent relation from whole-interval
position agreement; endpoint coincidence alone is insufficient.
-/
theorem opposite_of_reversed_positions {vertexCount count : Nat}
    (cells : VectorData (IndexedQuadrilateral vertexCount) count)
    (curves : VectorData (VectorData RationalCurve 4) count) (differentials : Differentials curves)
    (pair : (Fin count × Fin 4) × (Fin count × Fin 4))
    (incidence : ((cells.get pair.2.1).boundaryEdge pair.2.2) =
      ((cells.get pair.1.1).boundaryEdge pair.1.2).reverse)
    (domains : ∀ time, 0 ≤ time → time ≤ 1 →
      ((curves.get pair.1.1).get pair.1.2).denominatorAt (1 - time) ≠ 0 ∧
      ((curves.get pair.2.1).get pair.2.2).denominatorAt time ≠ 0)
    (positions : ∀ time, 0 ≤ time → time ≤ 1 →
      ((curves.get pair.2.1).get pair.2.2).point time =
        ((curves.get pair.1.1).get pair.1.2).point (1 - time)) :
    Opposite cells curves differentials pair := by
  refine ⟨incidence, fun time lower upper => ⟨positions time lower upper, ?_⟩⟩
  exact RationalCurve.Differential.tangent_of_interval_reversal
    ((differentials.get pair.1.1).get pair.1.2) ((differentials.get pair.2.1).get pair.2.2)
    (fun value first last => ⟨(domains value first last).1, (domains value first last).2,
      positions value first last⟩) time lower upper

/-- Sew genuine physical reverse sides after adding the original local Stokes comparisons.

Both original curve and differential banks remain indices of the coefficient
admissions. The independently retained programs cancel by finite polynomial
FTC. Original edge incidence and the exact occurrence permutation account
for multiplicity. The supplied side observation bank is consumed throughout
pair cancellation and ordered sewing; no output factory, outer output balance
or global Stokes premise is supplied.
-/
def sewn {vertexCount count : Nat} (cells : VectorData (IndexedQuadrilateral vertexCount) count)
    {areas : VectorData CachedProgram count} {programs : VectorData (VectorData RefinementProgram 4) count}
    {locals : Bank areas programs} {indices : List (Fin count)} (retained : SumComparison locals indices)
    (forms : VectorData (RationalFunction 2) 2) (curves : VectorData (VectorData RationalCurve 4) count)
    (differentials : Differentials curves)
    (admitted : ∀ cell side, ((programs.get cell).get side).Admits
      (RationalForm.coefficient forms ((curves.get cell).get side) ((differentials.get cell).get side)))
    (observations : VectorData (VectorData CoherentNamed 4) count)
    (observation_eq : ∀ cell side, (observations.get cell).get side = ((programs.get cell).get side).output)
    (outer : List (Fin count × Fin 4)) (pairs : List ((Fin count × Fin 4) × (Fin count × Fin 4)))
    (incidence : List.Perm (occurrences cells indices) (outer ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (opposite : ∀ pair ∈ pairs, Opposite cells curves differentials pair)
    (outerOutput : CoherentNamed)
    (outer_eq : outerOutput = RefinementProgram.outputSum (outer.map (occurrenceProgram programs))) :
    Equivalence.NamedEquivalent retained.area.name outerOutput.name := by
  have source_eq : retained.sides =
      RefinementProgram.outputSum ((occurrences cells indices).map (occurrenceProgram programs)) :=
    retained.sides_eq.trans (congrArg RefinementProgram.outputSum
      (occurrences_programs cells programs indices)).symm
  have pairsCompared : ∀ pair ∈ pairs, Equivalence.NamedEquivalent
      (CoherentNamed.add ((observations.get pair.1.1).get pair.1.2)
        ((observations.get pair.2.1).get pair.2.2)).name (CoherentNamed.Coherence.exact 0).name := by
    intro pair member
    exact (admitted pair.1.1 pair.1.2).reverse_output_zero_ofOutputs (admitted pair.2.1 pair.2.2) (by
      intro time lower upper
      have actual := (opposite pair member).2 time lower upper
      exact RationalForm.coefficient_reverse forms ((differentials.get pair.1.1).get pair.1.2)
        ((differentials.get pair.2.1).get pair.2.2) time actual.1 actual.2)
      ((observations.get pair.1.1).get pair.1.2) ((observations.get pair.2.1).get pair.2.2)
      (observation_eq pair.1.1 pair.1.2) (observation_eq pair.2.1 pair.2.2)
  exact retained.comparison.trans (RefinementProgram.outputSum_sewn_zero_ofObservations
    (occurrenceProgram programs) (fun occurrence => (observations.get occurrence.1).get occurrence.2)
    (fun occurrence => observation_eq occurrence.1 occurrence.2)
    (occurrences cells indices) outer pairs incidence pairsCompared
    retained.sides outerOutput source_eq outer_eq)

/-- Exact constructor provenance for a supplied admitted three-word addition controller.

The original coefficients, independent admissions, head observations and
all three whole folds remain the indices of the same cached controller.
-/
@[expose] def AdditionConstruction
    {common changed correction : VectorData RefinementProgram 4}
    (first second third : Fin 4 → Rational → Canonical)
    (firstAdmitted : ∀ side, (changed.get side).Admits (first side))
    (secondAdmitted : ∀ side, (common.get side).Admits (second side))
    (thirdAdmitted : ∀ side, (correction.get side).Admits (third side))
    (coefficients : ∀ side time, 0 ≤ time → time ≤ 1 → first side time = second side time + third side time)
    (firstHeads secondHeads thirdHeads : VectorData CoherentNamed 4)
    (firstHead : ∀ side, firstHeads.get side = (changed.get side).output)
    (secondHead : ∀ side, secondHeads.get side = (common.get side).output)
    (thirdHead : ∀ side, thirdHeads.get side = (correction.get side).output)
    (firstOutput secondOutput thirdOutput : CoherentNamed)
    (firstOriginal : firstOutput = RefinementProgram.outputSum (sidePrograms changed))
    (secondOriginal : secondOutput = RefinementProgram.outputSum (sidePrograms common))
    (thirdOriginal : thirdOutput = RefinementProgram.outputSum (sidePrograms correction))
    (addition : RefinementProgram.OutputSumAddition changed.get common.get correction.get [0, 1, 2, 3]) : Prop :=
  addition = (RefinementProgram.outputSum_add_ofObservations
      changed.get common.get correction.get firstHeads.get secondHeads.get thirdHeads.get
      firstHead secondHead thirdHead [0, 1, 2, 3] (fun side _ =>
        (firstAdmitted side).add_output_equivalent_ofOutputs (secondAdmitted side) (thirdAdmitted side)
          (coefficients side) (firstHeads.get side) (secondHeads.get side) (thirdHeads.get side)
          (firstHead side) (secondHead side) (thirdHead side))).ofOutputs
            firstOutput secondOutput thirdOutput firstOriginal secondOriginal thirdOriginal

/-- Exact finite-sample provenance for a retained operational zero comparison.

The original program's actual samples are zero at every finite stage. The
cached output readback and original zero-residual geometric comparison
determine its same operational controller; no zero output is assumed.
-/
@[expose] def ZeroConstruction (program : RefinementProgram) (output : CoherentNamed)
    (original : output = program.output) (samples : ∀ stage, (program.model stage).integralSample = 0)
    (retained : Equivalence.NamedEquivalent output.name (CoherentNamed.Coherence.exact 0).name) : Prop :=
  retained = (Eq.ndrec
    (motive := fun reading => Equivalence.NamedEquivalent output.name reading.name)
    (Equivalence.NamedEquivalent.refl output.name) original).trans
      ((Program.Comparison.output_equivalent_geometric program).trans
        ((Program.Comparison.geometricNamed_equivalent_of_samples_close program.geometric
          (Geometric.GeometricApproximation.exact 0) 0 (by decide) (by
            intro stage
            change Norm.Basic.normSq ((program.model stage).integralSample - 0) ≤ _
            rewrite [samples stage, Data.Gaussian.Basic.sub_self, Norm.Basic.normSq_zero,
              quarterRadius_eq_mul_pow,
              Data.Rat.Fraction.Field.zero_mul_direct]
            exact Data.Rat.Fraction.Order.Basic.le_refl 0)).trans
          (Geometric.Coherent.Comparison.geometricExact_equivalent_exact 0)))

/-- Derive a four-head closed correction while retaining its actual zero and reverse-FTC controllers.

The ordered heads are zero, forward, the SAME zero and backward. Genuine
zero samples and the original reversed coefficient admissions certify the
two supplied controllers. The original whole-fold identity is only cache
provenance; the resulting zero relation follows from finite source FTC.
-/
@[expose] def fourSideCancellation
    {programs : VectorData RefinementProgram 4} (coefficients : Fin 4 → Rational → Canonical)
    (admitted : ∀ side, (programs.get side).Admits (coefficients side))
    (heads : VectorData CoherentNamed 4)
    (original : ∀ side, heads.get side = (programs.get side).output)
    (samples : ∀ stage, ((programs.get 0).model stage).integralSample = 0)
    (reversed : ∀ time, 0 ≤ time → time ≤ 1 → coefficients 3 time = -coefficients 1 (1 - time))
    (zeroReading : Equivalence.NamedEquivalent (heads.get 0).name (CoherentNamed.Coherence.exact 0).name)
    (_zeroOriginal : ZeroConstruction (programs.get 0) (heads.get 0) (original 0) samples zeroReading)
    (reverseReading : Equivalence.NamedEquivalent (CoherentNamed.add (heads.get 1) (heads.get 3)).name
      (CoherentNamed.Coherence.exact 0).name)
    (_reverseOriginal : reverseReading = (admitted 1).reverse_output_zero_ofOutputs (admitted 3)
      reversed (heads.get 1) (heads.get 3) (original 1) (original 3))
    (output : CoherentNamed)
    (outputOriginal : output = Coherent.Additive.Sum.sumList
      [heads.get 0, heads.get 1, heads.get 0, heads.get 3]) :
    Equivalence.NamedEquivalent output.name (CoherentNamed.Coherence.exact 0).name := by
  let zero := CoherentNamed.Coherence.exact 0
  have tail := (Congruence.coherentAdd_respects (heads.get 0) zero
    (CoherentNamed.add (heads.get 3) zero) (heads.get 3)
      zeroReading (Arithmetic.Add.coherentAdd_zero_right (heads.get 3))).trans
        (Arithmetic.Add.coherentAdd_zero_left (heads.get 3))
  have middle := (Congruence.coherentAdd_respects (heads.get 1) (heads.get 1)
    (CoherentNamed.add (heads.get 0) (CoherentNamed.add (heads.get 3) zero))
    (heads.get 3) (Equivalence.NamedEquivalent.refl _) tail).trans reverseReading
  have actual := (Congruence.coherentAdd_respects (heads.get 0) zero
    (CoherentNamed.add (heads.get 1)
      (CoherentNamed.add (heads.get 0) (CoherentNamed.add (heads.get 3) zero))) zero
    zeroReading middle).trans (Arithmetic.Add.coherentAdd_zero_left zero)
  exact Eq.ndrec (motive := fun reading =>
    Equivalence.NamedEquivalent reading.name (CoherentNamed.Coherence.exact 0).name) actual outputOriginal.symm

/-- Adopt an admitted additive boundary whose actual correction occurrences cancel by finite reverse FTC.

The original area comparison, all three supplied source/head/whole banks
and the actual addition controller are retained. Its erased constructor
provenance is tied to genuine whole-cell admissions and coefficient
addition. The finite correction-pair permutation and actual reversed
coefficients derive cancellation internally; no output or Stokes equation
is supplied as a premise.
-/
def closedAddition {areaProgram : CachedProgram}
    {common changed correction : VectorData RefinementProgram 4}
    (original : SourceComparison areaProgram common)
    (first second third : Fin 4 → Rational → Canonical)
    (firstAdmitted : ∀ side, (changed.get side).Admits (first side))
    (secondAdmitted : ∀ side, (common.get side).Admits (second side))
    (thirdAdmitted : ∀ side, (correction.get side).Admits (third side))
    (coefficients : ∀ side time, 0 ≤ time → time ≤ 1 → first side time = second side time + third side time)
    (firstHeads secondHeads thirdHeads : VectorData CoherentNamed 4)
    (firstHead : ∀ side, firstHeads.get side = (changed.get side).output)
    (secondHead : ∀ side, secondHeads.get side = (common.get side).output)
    (thirdHead : ∀ side, thirdHeads.get side = (correction.get side).output)
    (firstOutput secondOutput thirdOutput : CoherentNamed)
    (firstOriginal : firstOutput = RefinementProgram.outputSum (sidePrograms changed))
    (secondOriginal : secondOutput = RefinementProgram.outputSum (sidePrograms common))
    (thirdOriginal : thirdOutput = RefinementProgram.outputSum (sidePrograms correction))
    (addition : RefinementProgram.OutputSumAddition changed.get common.get correction.get [0, 1, 2, 3])
    (_additionOriginal : AdditionConstruction first second third firstAdmitted secondAdmitted thirdAdmitted
      coefficients firstHeads secondHeads thirdHeads firstHead secondHead thirdHead
      firstOutput secondOutput thirdOutput firstOriginal secondOriginal thirdOriginal addition)
    (pairs : List (Fin 4 × Fin 4))
    (inventory : List.Perm [0, 1, 2, 3] (pairs.flatMap (fun pair => [pair.1, pair.2])))
    (reversed : ∀ pair ∈ pairs, ∀ time, 0 ≤ time → time ≤ 1 → third pair.2 time = -third pair.1 (1 - time)) :
    SourceComparison areaProgram changed := by
  have readings : addition.first = firstOutput ∧ addition.second = secondOutput ∧ addition.third = thirdOutput := by
    rewrite [_additionOriginal]
    exact RefinementProgram.OutputSumAddition.ofOutputs_outputs
      (source := changed.get) (left := common.get) (right := correction.get) (word := [0, 1, 2, 3])
      _ firstOutput secondOutput thirdOutput firstOriginal secondOriginal thirdOriginal
  let zero := CoherentNamed.Coherence.exact 0
  have cancelled := RefinementProgram.outputSum_sewn_zero_ofObservations correction.get thirdHeads.get thirdHead
    [0, 1, 2, 3] [] pairs inventory
    (fun pair member => (thirdAdmitted pair.1).reverse_output_zero_ofOutputs (thirdAdmitted pair.2)
      (reversed pair member) (thirdHeads.get pair.1) (thirdHeads.get pair.2)
      (thirdHead pair.1) (thirdHead pair.2)) thirdOutput zero thirdOriginal rfl
  let first := addition.first
  let second := addition.second
  let third := addition.third
  have firstRead : Equivalence.NamedEquivalent firstOutput.name first.name :=
    Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent firstOutput.name output.name)
      (Equivalence.NamedEquivalent.refl _) readings.1.symm
  have secondRead : Equivalence.NamedEquivalent second.name secondOutput.name :=
    Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent second.name output.name)
      (Equivalence.NamedEquivalent.refl _) readings.2.1
  have thirdRead : Equivalence.NamedEquivalent third.name thirdOutput.name :=
    Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent third.name output.name)
      (Equivalence.NamedEquivalent.refl _) readings.2.2
  have boundary := firstRead.trans (addition.equivalent.trans
    ((Congruence.coherentAdd_respects second secondOutput third thirdOutput secondRead thirdRead).trans
      ((Congruence.coherentAdd_respects secondOutput secondOutput thirdOutput zero
        (Equivalence.NamedEquivalent.refl _) cancelled).trans (Arithmetic.Add.coherentAdd_zero_right secondOutput))))
  have commonRead : Equivalence.NamedEquivalent original.sides.name secondOutput.name :=
    Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent original.sides.name output.name)
      (Equivalence.NamedEquivalent.refl _) (original.sides_eq.trans secondOriginal.symm)
  exact ofOutputs original.area firstOutput original.area_eq firstOriginal
    (original.comparison.trans (commonRead.trans boundary.symm))

/-- Adopt the original closed-boundary controller through its genuine four-head cancellation provenance.

The old area, addition controller and supplied correction-zero cache remain
actual runtime inputs. True samples, admissions and reversed coefficients
certify that same cache through the original four-head removal branch. No
replacement correction controller or desired source balance is introduced.
-/
@[expose] def closedAdditionOfCache {areaProgram : CachedProgram}
    {common changed correction : VectorData RefinementProgram 4}
    (original : SourceComparison areaProgram common)
    (first second third : Fin 4 → Rational → Canonical)
    (firstAdmitted : ∀ side, (changed.get side).Admits (first side))
    (secondAdmitted : ∀ side, (common.get side).Admits (second side))
    (thirdAdmitted : ∀ side, (correction.get side).Admits (third side))
    (coefficients : ∀ side time, 0 ≤ time → time ≤ 1 → first side time = second side time + third side time)
    (firstHeads secondHeads thirdHeads : VectorData CoherentNamed 4)
    (firstHead : ∀ side, firstHeads.get side = (changed.get side).output)
    (secondHead : ∀ side, secondHeads.get side = (common.get side).output)
    (thirdHead : ∀ side, thirdHeads.get side = (correction.get side).output)
    (firstOutput secondOutput thirdOutput : CoherentNamed)
    (firstOriginal : firstOutput = RefinementProgram.outputSum (sidePrograms changed))
    (secondOriginal : secondOutput = RefinementProgram.outputSum (sidePrograms common))
    (thirdOriginal : thirdOutput = RefinementProgram.outputSum (sidePrograms correction))
    (addition : RefinementProgram.OutputSumAddition changed.get common.get correction.get [0, 1, 2, 3])
    (_additionOriginal : AdditionConstruction first second third firstAdmitted secondAdmitted thirdAdmitted
      coefficients firstHeads secondHeads thirdHeads firstHead secondHead thirdHead
      firstOutput secondOutput thirdOutput firstOriginal secondOriginal thirdOriginal addition)
    (samples : ∀ stage, ((correction.get 0).model stage).integralSample = 0)
    (reversed : ∀ time, 0 ≤ time → time ≤ 1 → third 3 time = -third 1 (1 - time))
    (zeroReading : Equivalence.NamedEquivalent (thirdHeads.get 0).name (CoherentNamed.Coherence.exact 0).name)
    (zeroOriginal : ZeroConstruction (correction.get 0) (thirdHeads.get 0) (thirdHead 0) samples zeroReading)
    (reverseReading : Equivalence.NamedEquivalent (CoherentNamed.add (thirdHeads.get 1) (thirdHeads.get 3)).name
      (CoherentNamed.Coherence.exact 0).name)
    (reverseOriginal : reverseReading = (thirdAdmitted 1).reverse_output_zero_ofOutputs (thirdAdmitted 3)
      reversed (thirdHeads.get 1) (thirdHeads.get 3) (thirdHead 1) (thirdHead 3))
    (correctionOriginal : thirdOutput = Coherent.Additive.Sum.sumList
      [thirdHeads.get 0, thirdHeads.get 1, thirdHeads.get 0, thirdHeads.get 3])
    (cancelled : Equivalence.NamedEquivalent thirdOutput.name (CoherentNamed.Coherence.exact 0).name)
    (_cancelledOriginal : cancelled = fourSideCancellation third thirdAdmitted thirdHeads thirdHead samples
      reversed zeroReading zeroOriginal reverseReading reverseOriginal thirdOutput correctionOriginal) :
    SourceComparison areaProgram changed := by
  have readings : addition.first = firstOutput ∧ addition.second = secondOutput ∧ addition.third = thirdOutput := by
    rewrite [_additionOriginal]
    exact RefinementProgram.OutputSumAddition.ofOutputs_outputs
      (source := changed.get) (left := common.get) (right := correction.get) (word := [0, 1, 2, 3])
      _ firstOutput secondOutput thirdOutput firstOriginal secondOriginal thirdOriginal
  let zero := CoherentNamed.Coherence.exact 0
  let first := addition.first
  let second := addition.second
  let third := addition.third
  have firstRead : Equivalence.NamedEquivalent firstOutput.name first.name :=
    Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent firstOutput.name output.name)
      (Equivalence.NamedEquivalent.refl _) readings.1.symm
  have secondRead : Equivalence.NamedEquivalent second.name secondOutput.name :=
    Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent second.name output.name)
      (Equivalence.NamedEquivalent.refl _) readings.2.1
  have thirdRead : Equivalence.NamedEquivalent third.name thirdOutput.name :=
    Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent third.name output.name)
      (Equivalence.NamedEquivalent.refl _) readings.2.2
  have boundary := firstRead.trans (addition.equivalent.trans
    ((Congruence.coherentAdd_respects second secondOutput third thirdOutput secondRead thirdRead).trans
      ((Congruence.coherentAdd_respects secondOutput secondOutput thirdOutput zero
        (Equivalence.NamedEquivalent.refl _) cancelled).trans (Arithmetic.Add.coherentAdd_zero_right secondOutput))))
  have commonRead : Equivalence.NamedEquivalent original.sides.name secondOutput.name :=
    Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent original.sides.name output.name)
      (Equivalence.NamedEquivalent.refl _) (original.sides_eq.trans secondOriginal.symm)
  exact ofOutputs original.area firstOutput original.area_eq firstOriginal
    (original.comparison.trans (commonRead.trans boundary.symm))

/-- Derive a closed additive source from the genuine zero-integrand meaning of an independent correction family.

The same original area, admitted addition controller, side heads and whole
folds remain retained. The independent correction program has whole-box
residual and payment witnesses for zero; its original finite source
comparison transfers that meaning to the actual correction boundary.
No zero-output, angular cancellation or desired boundary balance is input.
-/
def closedAdditionOfIntegrates {areaProgram : CachedProgram}
    {common changed correction : VectorData RefinementProgram 4}
    (original : SourceComparison areaProgram common)
    (first second third : Fin 4 → Rational → Canonical)
    (firstAdmitted : ∀ side, (changed.get side).Admits (first side))
    (secondAdmitted : ∀ side, (common.get side).Admits (second side))
    (thirdAdmitted : ∀ side, (correction.get side).Admits (third side))
    (coefficients : ∀ side time, 0 ≤ time → time ≤ 1 → first side time = second side time + third side time)
    (firstHeads secondHeads thirdHeads : VectorData CoherentNamed 4)
    (firstHead : ∀ side, firstHeads.get side = (changed.get side).output)
    (secondHead : ∀ side, secondHeads.get side = (common.get side).output)
    (thirdHead : ∀ side, thirdHeads.get side = (correction.get side).output)
    (firstOutput secondOutput thirdOutput : CoherentNamed)
    (firstOriginal : firstOutput = RefinementProgram.outputSum (sidePrograms changed))
    (secondOriginal : secondOutput = RefinementProgram.outputSum (sidePrograms common))
    (thirdOriginal : thirdOutput = RefinementProgram.outputSum (sidePrograms correction))
    (addition : RefinementProgram.OutputSumAddition changed.get common.get correction.get [0, 1, 2, 3])
    (_additionOriginal : AdditionConstruction first second third firstAdmitted secondAdmitted thirdAdmitted
      coefficients firstHeads secondHeads thirdHeads firstHead secondHead thirdHead
      firstOutput secondOutput thirdOutput firstOriginal secondOriginal thirdOriginal addition)
    {box : Box} {horizontal vertical : Nat → Purelib.Polynomial.Multivariate.Sparse Rational 2}
    (family : Family (box := box) horizontal vertical) (scale : Rational)
    (correctionProgram : CachedProgram)
    (integrates : Family.Integrates family (fun _ => 0) scale correctionProgram)
    (correctionArea : CoherentNamed) (correctionAreaOriginal : correctionArea = correctionProgram.output)
    (correctionGeometric : Geometric.GeometricApproximation)
    (correctionGeometricOriginal : correctionGeometric = correctionProgram.geometric)
    (correctionComparison : SourceComparison correctionProgram correction) :
    SourceComparison areaProgram changed := by
  have readings : addition.first = firstOutput ∧ addition.second = secondOutput ∧ addition.third = thirdOutput := by
    rewrite [_additionOriginal]
    exact RefinementProgram.OutputSumAddition.ofOutputs_outputs
      (source := changed.get) (left := common.get) (right := correction.get) (word := [0, 1, 2, 3])
      _ firstOutput secondOutput thirdOutput firstOriginal secondOriginal thirdOriginal
  let zero := CoherentNamed.Coherence.exact 0
  let areaZero := integrates.zero_output_equivalent_ofObservations correctionArea correctionGeometric
    correctionAreaOriginal correctionGeometricOriginal
  have areaRead : Equivalence.NamedEquivalent correctionComparison.area.name correctionArea.name :=
    Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent correctionComparison.area.name output.name)
      (Equivalence.NamedEquivalent.refl _)
      (correctionComparison.area_eq.trans correctionAreaOriginal.symm)
  have sidesRead : Equivalence.NamedEquivalent thirdOutput.name correctionComparison.sides.name :=
    Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent thirdOutput.name output.name)
      (Equivalence.NamedEquivalent.refl _) (thirdOriginal.trans correctionComparison.sides_eq.symm)
  let cancelled := sidesRead.trans (correctionComparison.comparison.symm.trans (areaRead.trans areaZero))
  let first := addition.first
  let second := addition.second
  let third := addition.third
  have firstRead : Equivalence.NamedEquivalent firstOutput.name first.name :=
    Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent firstOutput.name output.name)
      (Equivalence.NamedEquivalent.refl _) readings.1.symm
  have secondRead : Equivalence.NamedEquivalent second.name secondOutput.name :=
    Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent second.name output.name)
      (Equivalence.NamedEquivalent.refl _) readings.2.1
  have thirdRead : Equivalence.NamedEquivalent third.name thirdOutput.name :=
    Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent third.name output.name)
      (Equivalence.NamedEquivalent.refl _) readings.2.2
  have boundary := firstRead.trans (addition.equivalent.trans
    ((Congruence.coherentAdd_respects second secondOutput third thirdOutput secondRead thirdRead).trans
      ((Congruence.coherentAdd_respects secondOutput secondOutput thirdOutput zero
        (Equivalence.NamedEquivalent.refl _) cancelled).trans (Arithmetic.Add.coherentAdd_zero_right secondOutput))))
  have commonRead : Equivalence.NamedEquivalent original.sides.name secondOutput.name :=
    Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent original.sides.name output.name)
      (Equivalence.NamedEquivalent.refl _) (original.sides_eq.trans secondOriginal.symm)
  exact ofOutputs original.area firstOutput original.area_eq firstOriginal
    (original.comparison.trans (commonRead.trans boundary.symm))

/-- The bounded original lookup word reads exactly the same original flattened program rows. -/
theorem lookup_programs {count : Nat} (programs : VectorData (VectorData RefinementProgram 4) count)
    (lookup : Fin count × Fin 4 → RefinementProgram)
    (original : ∀ occurrence, lookup occurrence = occurrenceProgram programs occurrence) :
    ∀ indices : List (Fin count),
      (indices.flatMap (fun index => [(index, 0), (index, 1), (index, 2), (index, 3)])).map lookup =
        indices.flatMap (fun index => sidePrograms (programs.get index))
  | [] => rfl
  | index :: remaining =>
      congrArg₂ List.cons (original (index, 0)) (congrArg₂ List.cons (original (index, 1))
        (congrArg₂ List.cons (original (index, 2)) (congrArg₂ List.cons (original (index, 3))
          (lookup_programs programs lookup original remaining))))

/-- Add actual local Stokes comparisons through their supplied original occurrence/head bank.

Each supplied local comparison retains its true area and four-side output.
Exact lookup provenance connects the same original program rows to the
retained heads. The observed append adopts each prefix and shared tail;
no output factory, source stage or proposed whole balance is used.
-/
def sum_ofObservations {count : Nat} {areas : VectorData CachedProgram count}
    {programs : VectorData (VectorData RefinementProgram 4) count}
    (locals : Bank areas programs) (lookup : Fin count × Fin 4 → RefinementProgram)
    (lookupOriginal : ∀ occurrence, lookup occurrence = occurrenceProgram programs occurrence)
    (heads : Fin count × Fin 4 → CoherentNamed)
    (headOriginal : ∀ occurrence, heads occurrence = (lookup occurrence).output) :
    (indices : List (Fin count)) → SumComparison locals indices
  | [] => sum locals []
  | index :: remaining =>
      let retained := sum_ofObservations locals lookup lookupOriginal heads headOriginal remaining
      let head := locals.get index
      let first := [(index, (0 : Fin 4)), (index, 1), (index, 2), (index, 3)]
      let tail := remaining.flatMap (fun cell => [(cell, (0 : Fin 4)), (cell, 1), (cell, 2), (cell, 3)])
      have firstOriginal : head.sides = RefinementProgram.outputSum (first.map lookup) :=
        head.sides_eq.trans (congrArg RefinementProgram.outputSum
          (lookup_programs programs lookup lookupOriginal [index])).symm
      have tailOriginal : retained.sides = RefinementProgram.outputSum (tail.map lookup) :=
        retained.sides_eq.trans (congrArg RefinementProgram.outputSum
          (lookup_programs programs lookup lookupOriginal remaining)).symm
      let joined := RefinementProgram.appendObservations lookup heads headOriginal
        first tail head.sides retained.sides firstOriginal tailOriginal
      let area := CoherentNamed.add head.area retained.area
      let comparison := (Congruence.coherentAdd_respects head.area head.sides retained.area retained.sides
        head.comparison retained.comparison).trans joined.2.val.symm
      have sidesOriginal : joined.1 = RefinementProgram.outputSum
          ((index :: remaining).flatMap (fun cell => sidePrograms (programs.get cell))) :=
        joined.2.property.trans (congrArg RefinementProgram.outputSum
          (lookup_programs programs lookup lookupOriginal (index :: remaining)))
      ⟨area, joined.1, comparison,
        congrArg (CoherentNamed.add head.area) retained.area_eq, sidesOriginal⟩

section Radial

open Purelib.Data.Rat
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Polygon
open Purelib.Data.List

/-- A retained physical one-form evaluates to zero on its same original zero tangent. -/
private theorem collapsed_coefficient
    (forms : VectorData (RationalFunction 2) 2) (curve : RationalCurve) (source : curve.Differential)
    (time : Rational) (stationary : source.tangent time = 0) :
    RationalForm.coefficient forms curve source time = 0 := by
  dsimp only [RationalForm.coefficient]
  rewrite [stationary]
  apply Canonical.ext
  · dsimp only [RationalForm.value]
    change (0 : Rational) * _ + 0 * _ = 0
    rewrite [Fraction.Field.zero_mul_direct, Fraction.Field.zero_mul_direct, Fraction.Field.zero_add]
    rfl
  · rfl

/-- Build only the missing proper tail folds of the same supplied zero-source observations. -/
private def collapsedTails {count : Nat} (programs : Fin count → RefinementProgram)
    (observations : Fin count → CoherentNamed) (original : ∀ index, observations index = (programs index).output)
    (zero : ∀ index, Equivalence.NamedEquivalent (observations index).name (CoherentNamed.Coherence.exact 0).name) :
    (faces : List (Fin count)) →
    (output : CoherentNamed) ×
      {_comparison : Equivalence.NamedEquivalent output.name (CoherentNamed.Coherence.exact 0).name //
        output = RefinementProgram.outputSum (faces.map programs)}
  | [] => ⟨CoherentNamed.Coherence.exact 0, ⟨Equivalence.NamedEquivalent.refl _, rfl⟩⟩
  | index :: remaining =>
      let tail := collapsedTails programs observations original zero remaining
      let head := observations index
      let output := CoherentNamed.add head tail.1
      let comparison := (Congruence.coherentAdd_respects head (CoherentNamed.Coherence.exact 0)
        tail.1 (CoherentNamed.Coherence.exact 0) (zero index) tail.2.val).trans
          (Arithmetic.Add.coherentAdd_zero_left _)
      ⟨output, ⟨comparison, congrArg₂ CoherentNamed.add (original index) tail.2.property⟩⟩

/-- The supplied complete collapsed fold is compared using only its original heads and newly needed proper tails. -/
private def collapsed_ofOutput {count : Nat} (programs : Fin count → RefinementProgram)
    (observations : Fin count → CoherentNamed) (original : ∀ index, observations index = (programs index).output)
    (zero : ∀ index, Equivalence.NamedEquivalent (observations index).name (CoherentNamed.Coherence.exact 0).name)
    (faces : List (Fin count)) (output : CoherentNamed)
    (outputOriginal : output = RefinementProgram.outputSum (faces.map programs)) :
    Equivalence.NamedEquivalent output.name (CoherentNamed.Coherence.exact 0).name :=
  match faces with
  | [] =>
      Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent output.name name)
        (Equivalence.NamedEquivalent.refl output.name)
        (congrArg (fun name : CoherentNamed => name.name) outputOriginal)
  | index :: remaining =>
      let tail := collapsedTails programs observations original zero remaining
      let head := observations index
      have same : output = CoherentNamed.add head tail.1 :=
        outputOriginal.trans (congrArg₂ CoherentNamed.add (original index) tail.2.property).symm
      let before := Eq.ndrec (motive := fun name => Equivalence.NamedEquivalent output.name name)
        (Equivalence.NamedEquivalent.refl output.name) (congrArg (fun name : CoherentNamed => name.name) same)
      before.trans ((Congruence.coherentAdd_respects head (CoherentNamed.Coherence.exact 0)
        tail.1 (CoherentNamed.Coherence.exact 0) (zero index) tail.2.val).trans
          (Arithmetic.Add.coherentAdd_zero_left _))

/-- Actual zero physical tangents derive zero of the same supplied collapsed-side source fold.

Every original program, differential and head observation is retained.
Constant-coefficient finite FTC supplies each local comparison. The whole
fold is the supplied original value; only previously unavailable proper
tails are formed. This says nothing about coordinate frame corrections
whose actual derivative on a collapsed physical side can be nonzero.
-/
def radial_collapsed_zero {count : Nat} (faces : List (Fin count))
    (forms : (Fin count × Fin 4) → VectorData (RationalFunction 2) 2)
    (curves : VectorData (VectorData RationalCurve 4) count) (differentials : Differentials curves)
    (programs : VectorData (VectorData RefinementProgram 4) count)
    (admitted : ∀ face, ((programs.get face).get 3).Admits
      (RationalForm.coefficient (forms (face, 3)) ((curves.get face).get 3)
        ((differentials.get face).get 3)))
    (observations : VectorData (VectorData CoherentNamed 4) count)
    (original : ∀ face, (observations.get face).get 3 = ((programs.get face).get 3).output)
    (stationary : ∀ face time, 0 ≤ time → time ≤ 1 → ((differentials.get face).get 3).tangent time = 0)
    (output : CoherentNamed)
    (outputOriginal : output = RefinementProgram.outputSum
      (faces.map fun face => (programs.get face).get 3)) :
    Equivalence.NamedEquivalent output.name (CoherentNamed.Coherence.exact 0).name := by
  have zero (face : Fin count) : Equivalence.NamedEquivalent
      ((observations.get face).get 3).name (CoherentNamed.Coherence.exact 0).name :=
    ((admitted face).congr (fun time lower upper =>
      collapsed_coefficient (forms (face, 3)) ((curves.get face).get 3)
        ((differentials.get face).get 3) time (stationary face time lower upper))).output_equivalent_exact_ofOutput
          0 ((observations.get face).get 3) (original face)
  exact collapsed_ofOutput (fun face => (programs.get face).get 3)
    (fun face => (observations.get face).get 3) original zero
    faces output outputOriginal

section

variable {vertexCount count : Nat} {owner : Stokes.Triangulation vertexCount count} {gluing : Gluing owner}

/-- Radial cells and checked inverse incidence retain the opposite endpoints of every original internal pair. -/
private theorem radialPairs_edges (checked : Incidence gluing)
    (cells : VectorData (IndexedQuadrilateral vertexCount) count)
    (cellsOriginal : ∀ face, cells.get face = IndexedQuadrilateral.ofTriangle (owner.faces face))
    (pair : (Fin count × Fin 4) × (Fin count × Fin 4)) (member : pair ∈ checked.radialPairs) :
    (cells.get pair.2.1).boundaryEdge pair.2.2 = ((cells.get pair.1.1).boundaryEdge pair.1.2).reverse := by
  obtain ⟨first, last, firstSide, lastSide, opposite⟩ := checked.radialPairs_corners pair member
  rewrite [firstSide, lastSide, cellsOriginal, cellsOriginal]
  exact (Corner.radialSide_edge last).trans
    (opposite.trans (congrArg Stokes.OrientedEdge.reverse (Corner.radialSide_edge first)).symm)

/-- Sew a genuine radial triangle source bank by its original checked incidence and actual physical tangents.

The original local curvature/source comparisons and all supplied head and
whole observations remain inputs. The original inverse occurrence tables
construct the active boundary and internal reverse pairs; each fourth
physical side cancels from its actual zero tangent and independent source
admission. No Stokes, output balance, Euler charge or winding relation is
supplied. The same common physical form can be nonlinear and nonflat.
-/
def sewn_radial (checked : Incidence gluing)
    (cells : VectorData (IndexedQuadrilateral vertexCount) count)
    (cellsOriginal : ∀ face, cells.get face = IndexedQuadrilateral.ofTriangle (owner.faces face))
    (faces : List (Fin count)) (facesOriginal : faces = List.ofFn fun face : Fin count => face)
    {areas : VectorData CachedProgram count} {programs : VectorData (VectorData RefinementProgram 4) count}
    {locals : Bank areas programs}
    (retained : SumComparison locals faces)
    (forms : VectorData (RationalFunction 2) 2) (curves : VectorData (VectorData RationalCurve 4) count)
    (differentials : Differentials curves)
    (admitted : ∀ face side, ((programs.get face).get side).Admits
      (RationalForm.coefficient forms ((curves.get face).get side) ((differentials.get face).get side)))
    (observations : VectorData (VectorData CoherentNamed 4) count)
    (original : ∀ face side, (observations.get face).get side = ((programs.get face).get side).output)
    (opposite : ∀ pair ∈ checked.radialPairs, ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      ((curves.get pair.2.1).get pair.2.2).point time =
        ((curves.get pair.1.1).get pair.1.2).point (1 - time) ∧
      ((differentials.get pair.2.1).get pair.2.2).tangent time =
        -((differentials.get pair.1.1).get pair.1.2).tangent (1 - time))
    (stationary : ∀ face time, 0 ≤ time → time ≤ 1 → ((differentials.get face).get 3).tangent time = 0)
    (outer collapsed : CoherentNamed)
    (outerOriginal : outer = RefinementProgram.outputSum (checked.radialBoundary.map (occurrenceProgram programs)))
    (collapsedOriginal : collapsed = RefinementProgram.outputSum
      ((Incidence.radialCollapsed owner).map (occurrenceProgram programs))) :
    Equivalence.NamedEquivalent retained.area.name outer.name := by
  let zero := CoherentNamed.Coherence.exact 0
  have collapsedEq : collapsed = RefinementProgram.outputSum
      (faces.map fun face => (programs.get face).get 3) := by
    apply collapsedOriginal.trans
    apply congrArg RefinementProgram.outputSum
    rewrite [facesOriginal]
    dsimp only [Incidence.radialCollapsed]
    rewrite [OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn]
    rfl
  let erased := radial_collapsed_zero faces (fun _ => forms) curves differentials programs
    (fun face => admitted face 3) observations (fun face => original face 3) stationary collapsed collapsedEq
  let joined := RefinementProgram.appendObservations (occurrenceProgram programs)
    (fun occurrence => (observations.get occurrence.1).get occurrence.2)
    (fun occurrence => original occurrence.1 occurrence.2)
    checked.radialBoundary (Incidence.radialCollapsed owner) outer collapsed outerOriginal collapsedOriginal
  have incidence : List.Perm (occurrences cells faces)
      ((checked.radialBoundary ++ Incidence.radialCollapsed owner) ++
        checked.radialPairs.flatMap (fun pair => [pair.1, pair.2])) := by
    rewrite [facesOriginal]
    exact checked.radial_occurrence_permutation
  have actual := sewn cells retained forms curves differentials admitted observations original
    (checked.radialBoundary ++ Incidence.radialCollapsed owner) checked.radialPairs incidence
    (fun pair member => ⟨radialPairs_edges checked cells cellsOriginal pair member, opposite pair member⟩)
    joined.1 joined.2.property
  exact actual.trans (joined.2.val.trans
    ((Congruence.coherentAdd_respects outer outer collapsed zero (Equivalence.NamedEquivalent.refl _) erased).trans
      (Arithmetic.Add.coherentAdd_zero_right outer)))

end

end Radial

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.SourceComparison

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.SourceComparison

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)

/-- Derive the observed boundary comparison using the supplied addition and zero-area controllers.

The original observations, whole outputs, area comparison and paid correction
are reused to relate the retained original area to the changed boundary.
-/
private def closedAdditionObservedComparison {areaProgram : CachedProgram}
    {common changed correction : VectorData RefinementProgram 4}
    (original : SourceComparison areaProgram common)
    (first second third : Fin 4 → Rational → Canonical)
    (firstAdmitted : ∀ side, (changed.get side).Admits (first side))
    (secondAdmitted : ∀ side, (common.get side).Admits (second side))
    (thirdAdmitted : ∀ side, (correction.get side).Admits (third side))
    (coefficients : ∀ side time, 0 ≤ time → time ≤ 1 → first side time = second side time + third side time)
    (firstObservations : ∀ side, (changed.get side).Observation)
    (secondObservations : ∀ side, (common.get side).Observation)
    (thirdObservations : ∀ side, (correction.get side).Observation)
    (firstOutput secondOutput thirdOutput : CoherentNamed)
    (firstOriginal : firstOutput = RefinementProgram.outputSum (sidePrograms changed))
    (secondOriginal : secondOutput = RefinementProgram.outputSum (sidePrograms common))
    (thirdOriginal : thirdOutput = RefinementProgram.outputSum (sidePrograms correction))
    {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    (family : Family (box := box) horizontal vertical) (scale : Rational) (correctionProgram : CachedProgram)
    (integrates : Family.Integrates family (fun _ => 0) scale correctionProgram)
    (correctionArea : CoherentNamed) (correctionAreaOriginal : correctionArea = correctionProgram.output)
    (correctionGeometric : Geometric.GeometricApproximation)
    (correctionGeometricOriginal : correctionGeometric = correctionProgram.geometric)
    (areaZero : Equivalence.NamedEquivalent correctionArea.name (CoherentNamed.Coherence.exact 0).name)
    (_areaZeroOriginal : areaZero = integrates.zero_output_equivalent_ofObservations
      correctionArea correctionGeometric correctionAreaOriginal correctionGeometricOriginal)
    (correctionComparison : SourceComparison correctionProgram correction) :
    Equivalence.NamedEquivalent original.area.name firstOutput.name := by
  let compared (side : Fin 4) (_member : side ∈ [0, 1, 2, 3]) :=
    (firstAdmitted side).add_output_equivalent_ofObservations (secondAdmitted side) (thirdAdmitted side)
      (coefficients side) (firstObservations side) (secondObservations side) (thirdObservations side)
  let addition := RefinementProgram.outputSum_add_ofWholeObservations changed.get common.get correction.get
    (fun side => (firstObservations side).output) (fun side => (secondObservations side).output)
    (fun side => (thirdObservations side).output) (fun side => (firstObservations side).output_original)
    (fun side => (secondObservations side).output_original) (fun side => (thirdObservations side).output_original)
    [0, 1, 2, 3] compared firstOutput secondOutput thirdOutput firstOriginal secondOriginal thirdOriginal
  have readings := RefinementProgram.outputSum_add_ofWholeObservations_outputs changed.get common.get correction.get
    (fun side => (firstObservations side).output) (fun side => (secondObservations side).output)
    (fun side => (thirdObservations side).output) (fun side => (firstObservations side).output_original)
    (fun side => (secondObservations side).output_original) (fun side => (thirdObservations side).output_original)
    [0, 1, 2, 3] compared firstOutput secondOutput thirdOutput firstOriginal secondOriginal thirdOriginal
  let firstRead := Eq.mp (congrArg (fun head : CoherentNamed => Equivalence.NamedEquivalent head.name
    (CoherentNamed.add addition.second addition.third).name) readings.1) addition.equivalent
  let additionRead := Eq.mp (congrArg (fun head : CoherentNamed =>
    Equivalence.NamedEquivalent firstOutput.name head.name)
      (congrArg₂ CoherentNamed.add readings.2.1 readings.2.2)) firstRead
  have areaReading : correctionComparison.area = correctionArea :=
    correctionComparison.area_eq.trans correctionAreaOriginal.symm
  have sideReading : correctionComparison.sides = thirdOutput :=
    correctionComparison.sides_eq.trans thirdOriginal.symm
  let areaPaid := Eq.mpr (congrArg (fun head : CoherentNamed =>
    Equivalence.NamedEquivalent head.name (CoherentNamed.Coherence.exact 0).name) areaReading) areaZero
  let cancelled := Eq.mp (congrArg (fun head : CoherentNamed =>
    Equivalence.NamedEquivalent head.name (CoherentNamed.Coherence.exact 0).name) sideReading)
      (correctionComparison.comparison.symm.trans areaPaid)
  let boundary := additionRead.trans
    ((Congruence.coherentAdd_respects secondOutput secondOutput thirdOutput (CoherentNamed.Coherence.exact 0)
      (Equivalence.NamedEquivalent.refl _) cancelled).trans (Arithmetic.Add.coherentAdd_zero_right secondOutput))
  have commonReading : original.sides = secondOutput := original.sides_eq.trans secondOriginal.symm
  let commonPaid := Eq.mp (congrArg (fun head : CoherentNamed =>
    Equivalence.NamedEquivalent original.area.name head.name) commonReading) original.comparison
  exact commonPaid.trans boundary.symm

/-- Derive a closed additive boundary from the same complete programme observations and genuine zero-area payment.

Actual coefficient admissions and their pointwise addition derive the
three-word output controller through the original complete observations.
All supplied whole outputs, the old area comparison and the independent
correction-area zero controller are adopted. No boundary cancellation or
source balance is supplied, and no programme observation is prepared.
-/
@[noinline] def closedAdditionOfObservedIntegrates {areaProgram : CachedProgram}
    {common changed correction : VectorData RefinementProgram 4}
    (original : SourceComparison areaProgram common)
    (first second third : Fin 4 → Rational → Canonical)
    (firstAdmitted : ∀ side, (changed.get side).Admits (first side))
    (secondAdmitted : ∀ side, (common.get side).Admits (second side))
    (thirdAdmitted : ∀ side, (correction.get side).Admits (third side))
    (coefficients : ∀ side time, 0 ≤ time → time ≤ 1 → first side time = second side time + third side time)
    (firstObservations : ∀ side, (changed.get side).Observation)
    (secondObservations : ∀ side, (common.get side).Observation)
    (thirdObservations : ∀ side, (correction.get side).Observation)
    (firstOutput secondOutput thirdOutput : CoherentNamed)
    (firstOriginal : firstOutput = RefinementProgram.outputSum (sidePrograms changed))
    (secondOriginal : secondOutput = RefinementProgram.outputSum (sidePrograms common))
    (thirdOriginal : thirdOutput = RefinementProgram.outputSum (sidePrograms correction))
    {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    (family : Family (box := box) horizontal vertical) (scale : Rational) (correctionProgram : CachedProgram)
    (integrates : Family.Integrates family (fun _ => 0) scale correctionProgram)
    (correctionArea : CoherentNamed) (correctionAreaOriginal : correctionArea = correctionProgram.output)
    (correctionGeometric : Geometric.GeometricApproximation)
    (correctionGeometricOriginal : correctionGeometric = correctionProgram.geometric)
    (areaZero : Equivalence.NamedEquivalent correctionArea.name (CoherentNamed.Coherence.exact 0).name)
    (_areaZeroOriginal : areaZero = integrates.zero_output_equivalent_ofObservations
      correctionArea correctionGeometric correctionAreaOriginal correctionGeometricOriginal)
    (correctionComparison : SourceComparison correctionProgram correction) :
    SourceComparison areaProgram changed :=
  ofOutputs original.area firstOutput original.area_eq firstOriginal
    (closedAdditionObservedComparison original first second third
      firstAdmitted secondAdmitted thirdAdmitted coefficients firstObservations secondObservations thirdObservations
      firstOutput secondOutput thirdOutput firstOriginal secondOriginal thirdOriginal family scale correctionProgram
      integrates correctionArea correctionAreaOriginal correctionGeometric correctionGeometricOriginal
      areaZero _areaZeroOriginal correctionComparison)

/-- Closed observed addition retains the old area and the supplied changed-boundary whole output literally. -/
theorem closedAdditionOfObservedIntegrates_outputs {areaProgram : CachedProgram}
    {common changed correction : VectorData RefinementProgram 4}
    (original : SourceComparison areaProgram common)
    (first second third : Fin 4 → Rational → Canonical)
    (firstAdmitted : ∀ side, (changed.get side).Admits (first side))
    (secondAdmitted : ∀ side, (common.get side).Admits (second side))
    (thirdAdmitted : ∀ side, (correction.get side).Admits (third side))
    (coefficients : ∀ side time, 0 ≤ time → time ≤ 1 → first side time = second side time + third side time)
    (firstObservations : ∀ side, (changed.get side).Observation)
    (secondObservations : ∀ side, (common.get side).Observation)
    (thirdObservations : ∀ side, (correction.get side).Observation)
    (firstOutput secondOutput thirdOutput : CoherentNamed)
    (firstOriginal : firstOutput = RefinementProgram.outputSum (sidePrograms changed))
    (secondOriginal : secondOutput = RefinementProgram.outputSum (sidePrograms common))
    (thirdOriginal : thirdOutput = RefinementProgram.outputSum (sidePrograms correction))
    {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    (family : Family (box := box) horizontal vertical) (scale : Rational) (correctionProgram : CachedProgram)
    (integrates : Family.Integrates family (fun _ => 0) scale correctionProgram)
    (correctionArea : CoherentNamed) (correctionAreaOriginal : correctionArea = correctionProgram.output)
    (correctionGeometric : Geometric.GeometricApproximation)
    (correctionGeometricOriginal : correctionGeometric = correctionProgram.geometric)
    (areaZero : Equivalence.NamedEquivalent correctionArea.name (CoherentNamed.Coherence.exact 0).name)
    (areaZeroOriginal : areaZero = integrates.zero_output_equivalent_ofObservations
      correctionArea correctionGeometric correctionAreaOriginal correctionGeometricOriginal)
    (correctionComparison : SourceComparison correctionProgram correction) :
    let retained := closedAdditionOfObservedIntegrates original first second third
      firstAdmitted secondAdmitted thirdAdmitted coefficients firstObservations secondObservations thirdObservations
      firstOutput secondOutput thirdOutput firstOriginal secondOriginal thirdOriginal family scale correctionProgram
      integrates correctionArea correctionAreaOriginal correctionGeometric correctionGeometricOriginal
      areaZero areaZeroOriginal correctionComparison
    retained.area = original.area ∧ retained.sides = firstOutput := by
  exact ofOutputs_outputs original.area firstOutput original.area_eq firstOriginal
    (closedAdditionObservedComparison original first second third
      firstAdmitted secondAdmitted thirdAdmitted coefficients firstObservations secondObservations thirdObservations
      firstOutput secondOutput thirdOutput firstOriginal secondOriginal thirdOriginal family scale correctionProgram
      integrates correctionArea correctionAreaOriginal correctionGeometric correctionGeometricOriginal
      areaZero areaZeroOriginal correctionComparison)

/-- Compare two retained area banks through their same ordered forward-parameterized boundary.

Each independently admitted side and its complete observation keep their
original programme owners. The supplied endpoint, range and finite first-jet
bounds prove the reparameterization payment, while the coefficient chain
expresses the actual matching physical boundary. Both original area/source
banks are returned unchanged; no area, boundary-output or global-region
comparison is assumed. Reversed boundary orientation requires its own signed
reversal construction.
-/
def compare_forward_boundary {firstArea lastArea : CachedProgram}
    {firstPrograms lastPrograms : VectorData RefinementProgram 4}
    (first : SourceComparison firstArea firstPrograms) (last : SourceComparison lastArea lastPrograms)
    (firstCoefficients lastCoefficients : Fin 4 → Rational → Canonical)
    (firstAdmitted : ∀ side, (firstPrograms.get side).Admits (firstCoefficients side))
    (lastAdmitted : ∀ side, (lastPrograms.get side).Admits (lastCoefficients side))
    (maps tangents : Fin 4 → Rational → Rational)
    (initial : ∀ side, maps side 0 = 0) (terminal : ∀ side, maps side 1 = 1)
    (inside : ∀ side time, 0 ≤ time → time ≤ 1 → 0 ≤ maps side time ∧ maps side time ≤ 1)
    (tangentBounds displacementBounds remainderBounds : Fin 4 → Rational)
    (tangentNonnegative : ∀ side, 0 ≤ tangentBounds side)
    (remainderNonnegative : ∀ side, 0 ≤ remainderBounds side)
    (tangent_le : ∀ side time, 0 ≤ time → time ≤ 1 → (tangents side time) ^ 2 ≤ tangentBounds side)
    (displacement : ∀ side firstTime lastTime, 0 ≤ firstTime → firstTime ≤ 1 → 0 ≤ lastTime → lastTime ≤ 1 →
      (maps side firstTime - maps side lastTime) ^ 2 ≤ displacementBounds side * (firstTime - lastTime) ^ 2)
    (remainder : ∀ side firstTime lastTime, 0 ≤ firstTime → firstTime ≤ 1 → 0 ≤ lastTime → lastTime ≤ 1 →
      (maps side firstTime - maps side lastTime - tangents side lastTime * (firstTime - lastTime)) ^ 2 ≤
        remainderBounds side * (firstTime - lastTime) ^ 4)
    (chain : ∀ side time, 0 ≤ time → time ≤ 1 →
      lastCoefficients side time = firstCoefficients side (maps side time) * (⟨tangents side time, 0⟩ : Canonical))
    (firstObservations : ∀ side : Fin 4, (firstPrograms.get side).Observation)
    (lastObservations : ∀ side : Fin 4, (lastPrograms.get side).Observation) :
    (retainedFirst : {value : SourceComparison firstArea firstPrograms // value = first}) ×
      (retainedLast : {value : SourceComparison lastArea lastPrograms // value = last}) ×
        Equivalence.NamedEquivalent retainedFirst.val.area.name retainedLast.val.area.name := by
  let rows := fun side => RefinementProgram.Admits.reparameterization_output_equivalent_ofObservations
    (firstAdmitted side) (lastAdmitted side) (maps side) (tangents side) (initial side) (terminal side)
    (inside side) (tangentBounds side) (displacementBounds side) (remainderBounds side)
    (tangentNonnegative side) (remainderNonnegative side) (tangent_le side) (displacement side)
    (remainder side) (chain side) (firstObservations side) (lastObservations side)
  let sides := RefinementProgram.outputSum_map_compare_ofObservations firstPrograms.get lastPrograms.get
    (fun side => (firstObservations side).output) (fun side => (lastObservations side).output)
    (fun side => (firstObservations side).output_original)
    (fun side => (lastObservations side).output_original) rows [0, 1, 2, 3] first.sides last.sides
    first.sides_eq last.sides_eq
  have original := RefinementProgram.outputSum_map_compare_ofObservations_original firstPrograms.get lastPrograms.get
    (fun side => (firstObservations side).output) (fun side => (lastObservations side).output)
    (fun side => (firstObservations side).output_original)
    (fun side => (lastObservations side).output_original) rows [0, 1, 2, 3] first.sides last.sides
    first.sides_eq last.sides_eq
  have boundary : Equivalence.NamedEquivalent first.sides.name last.sides.name :=
    Eq.ndrec (motive := fun head : CoherentNamed => Equivalence.NamedEquivalent head.name last.sides.name)
      (Eq.ndrec (motive := fun head : CoherentNamed => Equivalence.NamedEquivalent sides.first.name head.name)
        sides.equivalent original.2) original.1
  exact ⟨⟨first, rfl⟩, ⟨last, rfl⟩, first.comparison.trans (boundary.trans last.comparison.symm)⟩

/-- Forward boundary comparison returns both original area/source banks literally. -/
theorem compare_forward_boundary_original {firstArea lastArea : CachedProgram}
    {firstPrograms lastPrograms : VectorData RefinementProgram 4}
    (first : SourceComparison firstArea firstPrograms) (last : SourceComparison lastArea lastPrograms)
    (firstCoefficients lastCoefficients : Fin 4 → Rational → Canonical)
    (firstAdmitted : ∀ side, (firstPrograms.get side).Admits (firstCoefficients side))
    (lastAdmitted : ∀ side, (lastPrograms.get side).Admits (lastCoefficients side))
    (maps tangents : Fin 4 → Rational → Rational)
    (initial : ∀ side, maps side 0 = 0) (terminal : ∀ side, maps side 1 = 1)
    (inside : ∀ side time, 0 ≤ time → time ≤ 1 → 0 ≤ maps side time ∧ maps side time ≤ 1)
    (tangentBounds displacementBounds remainderBounds : Fin 4 → Rational)
    (tangentNonnegative : ∀ side, 0 ≤ tangentBounds side)
    (remainderNonnegative : ∀ side, 0 ≤ remainderBounds side)
    (tangent_le : ∀ side time, 0 ≤ time → time ≤ 1 → (tangents side time) ^ 2 ≤ tangentBounds side)
    (displacement : ∀ side firstTime lastTime, 0 ≤ firstTime → firstTime ≤ 1 → 0 ≤ lastTime → lastTime ≤ 1 →
      (maps side firstTime - maps side lastTime) ^ 2 ≤ displacementBounds side * (firstTime - lastTime) ^ 2)
    (remainder : ∀ side firstTime lastTime, 0 ≤ firstTime → firstTime ≤ 1 → 0 ≤ lastTime → lastTime ≤ 1 →
      (maps side firstTime - maps side lastTime - tangents side lastTime * (firstTime - lastTime)) ^ 2 ≤
        remainderBounds side * (firstTime - lastTime) ^ 4)
    (chain : ∀ side time, 0 ≤ time → time ≤ 1 →
      lastCoefficients side time = firstCoefficients side (maps side time) * (⟨tangents side time, 0⟩ : Canonical))
    (firstObservations : ∀ side : Fin 4, (firstPrograms.get side).Observation)
    (lastObservations : ∀ side : Fin 4, (lastPrograms.get side).Observation) :
    let retained := compare_forward_boundary first last firstCoefficients lastCoefficients firstAdmitted lastAdmitted
      maps tangents initial terminal inside tangentBounds displacementBounds remainderBounds tangentNonnegative
      remainderNonnegative tangent_le displacement remainder chain firstObservations lastObservations
    retained.1.val = first ∧ retained.2.1.val = last := by
  exact ⟨rfl, rfl⟩

open Purelib.Geometry.Plane
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Data.Vector (DependentVector)

/-- Compare two retained area banks using actual forward-matched boundary curves and tangent jets.

The original form, both curve and differential banks, all four programme
observations and both area/source parents remain supplied. Genuine points
and real-scaled tangents derive the coefficient chains used for the bounded
forward clocks; no output or area equality is assumed. The returned tuple
keeps both original parents. Reverse orientation requires the signed route.
-/
def compare_forward_curves {firstArea lastArea : CachedProgram}
    {firstPrograms lastPrograms : VectorData RefinementProgram 4}
    (first : SourceComparison firstArea firstPrograms) (last : SourceComparison lastArea lastPrograms)
    (forms : VectorData (RationalFunction 2) 2)
    (firstCurves lastCurves : VectorData RationalCurve 4)
    (firstDifferentials : DependentVector (fun side : Fin 4 => (firstCurves.get side).Differential))
    (lastDifferentials : DependentVector (fun side : Fin 4 => (lastCurves.get side).Differential))
    (firstAdmitted : ∀ side, (firstPrograms.get side).Admits
      (RationalForm.coefficient forms (firstCurves.get side) (firstDifferentials.get side)))
    (lastAdmitted : ∀ side, (lastPrograms.get side).Admits
      (RationalForm.coefficient forms (lastCurves.get side) (lastDifferentials.get side)))
    (maps tangents : Fin 4 → Rational → Rational)
    (initial : ∀ side, maps side 0 = 0) (terminal : ∀ side, maps side 1 = 1)
    (inside : ∀ side time, 0 ≤ time → time ≤ 1 → 0 ≤ maps side time ∧ maps side time ≤ 1)
    (tangentBounds displacementBounds remainderBounds : Fin 4 → Rational)
    (tangentNonnegative : ∀ side, 0 ≤ tangentBounds side)
    (remainderNonnegative : ∀ side, 0 ≤ remainderBounds side)
    (tangent_le : ∀ side time, 0 ≤ time → time ≤ 1 → (tangents side time) ^ 2 ≤ tangentBounds side)
    (displacement : ∀ side firstTime lastTime, 0 ≤ firstTime → firstTime ≤ 1 → 0 ≤ lastTime → lastTime ≤ 1 →
      (maps side firstTime - maps side lastTime) ^ 2 ≤ displacementBounds side * (firstTime - lastTime) ^ 2)
    (remainder : ∀ side firstTime lastTime, 0 ≤ firstTime → firstTime ≤ 1 → 0 ≤ lastTime → lastTime ≤ 1 →
      (maps side firstTime - maps side lastTime - tangents side lastTime * (firstTime - lastTime)) ^ 2 ≤
        remainderBounds side * (firstTime - lastTime) ^ 4)
    (points : ∀ side time, 0 ≤ time → time ≤ 1 →
      (lastCurves.get side).point time = (firstCurves.get side).point (maps side time))
    (tangent : ∀ side time, 0 ≤ time → time ≤ 1 →
      (lastDifferentials.get side).tangent time =
        (firstDifferentials.get side).tangent (maps side time) * (⟨tangents side time, 0⟩ : Canonical))
    (firstObservations : ∀ side : Fin 4, (firstPrograms.get side).Observation)
    (lastObservations : ∀ side : Fin 4, (lastPrograms.get side).Observation) :
    (retainedFirst : {value : SourceComparison firstArea firstPrograms // value = first}) ×
      (retainedLast : {value : SourceComparison lastArea lastPrograms // value = last}) ×
        Equivalence.NamedEquivalent retainedFirst.val.area.name retainedLast.val.area.name :=
  compare_forward_boundary first last
    (fun side => RationalForm.coefficient forms (firstCurves.get side) (firstDifferentials.get side))
    (fun side => RationalForm.coefficient forms (lastCurves.get side) (lastDifferentials.get side))
    firstAdmitted lastAdmitted maps tangents initial terminal inside tangentBounds displacementBounds remainderBounds
    tangentNonnegative remainderNonnegative tangent_le displacement remainder
    (fun side time lower upper => RationalForm.coefficient_of_point_scaled_tangent forms
      (firstDifferentials.get side) (lastDifferentials.get side) (maps side time) time (tangents side time)
      (points side time lower upper) (tangent side time lower upper)) firstObservations lastObservations

section SewnPathComparison

open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)

universe u v

/-- Original sewing curves and saved observations yield one reversed row comparison.

The point and tangent correspondence derive the coefficient relation; the
original occurrence path, programmes, stages and completed fold are retained.
-/
def compare_reversed_row {firstCount lastCount : Nat}
    (firstPrograms : VectorData (VectorData RefinementProgram 4) firstCount)
    (lastPrograms : VectorData (VectorData RefinementProgram 4) lastCount)
    (firstCurves : VectorData (VectorData RationalCurve 4) firstCount)
    (lastCurves : VectorData (VectorData RationalCurve 4) lastCount)
    (firstDifferentials : Differentials firstCurves) (lastDifferentials : Differentials lastCurves)
    (forms : VectorData (RationalFunction 2) 2) (source : Fin firstCount × Fin 4)
    {Point : Type u} {Step : Point → Point → Type v} {Included : Point → Prop}
    {start : Point} {vertices : List Point} (path : Purelib.Data.List.Path Step Included start vertices)
    (read : ∀ {a b}, Step a b → Fin lastCount × Fin 4)
    (firstAdmitted : ∀ cell side, ((firstPrograms.get cell).get side).Admits
      (RationalForm.coefficient forms ((firstCurves.get cell).get side) ((firstDifferentials.get cell).get side)))
    (lastAdmitted : ∀ cell side, ((lastPrograms.get cell).get side).Admits
      (RationalForm.coefficient forms ((lastCurves.get cell).get side) ((lastDifferentials.get cell).get side)))
    (coordinate : Point → Rational) (maps tangents : Fin vertices.length → Rational → Rational)
    (initial : ∀ step, maps step 0 = coordinate (path.sourceIndex step))
    (finish : ∀ step, maps step 1 = coordinate (path.targetIndex step))
    (inside : ∀ step time, 0 ≤ time → time ≤ 1 → 0 ≤ maps step time ∧ maps step time ≤ 1)
    (tangentBounds displacementBounds remainderBounds : Fin vertices.length → Rational)
    (tangent_le : ∀ step time, 0 ≤ time → time ≤ 1 → (tangents step time) ^ 2 ≤ tangentBounds step)
    (displacement : ∀ step x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (maps step x - maps step y) ^ 2 ≤ displacementBounds step * (x - y) ^ 2)
    (remainder : ∀ step x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (maps step x - maps step y - tangents step y * (x - y)) ^ 2 ≤ remainderBounds step * (x - y) ^ 4)
    (points : ∀ step time, 0 ≤ time → time ≤ 1 →
      ((lastCurves.get (read (path.step step)).1).get (read (path.step step)).2).point time =
        ((firstCurves.get source.1).get source.2).point (maps step time))
    (tangent : ∀ step time, 0 ≤ time → time ≤ 1 →
      ((lastDifferentials.get (read (path.step step)).1).get (read (path.step step)).2).tangent time =
        ((firstDifferentials.get source.1).get source.2).tangent (maps step time) *
          (⟨tangents step time, 0⟩ : Canonical))
    (firstEndpoint : coordinate start = 1) (lastEndpoint : coordinate path.terminal = 0)
    (stages : ∀ depth, RefinementProgram.PrimitiveStage ((firstPrograms.get source.1).get source.2) depth)
    (firstObservations : ∀ cell side, ((firstPrograms.get cell).get side).Observation)
    (lastObservations : ∀ cell side, ((lastPrograms.get cell).get side).Observation)
    (fold : Sum.ObservedFold (fun step => (lastObservations (read (path.step step)).1
      (read (path.step step)).2).output) (fun step => (lastObservations (read (path.step step)).1
      (read (path.step step)).2).geometric) path.positions) :
    Equivalence.NamedEquivalent (CoherentNamed.neg (firstObservations source.1 source.2).output).name
      fold.value.name := by
  exact RefinementProgram.reversed_path_output_equivalent_ofObservedFold path
    (fun step => (lastPrograms.get (read step).1).get (read step).2)
    (fun step => RationalForm.coefficient forms ((lastCurves.get (read step).1).get (read step).2)
      ((lastDifferentials.get (read step).1).get (read step).2))
    (fun step => lastAdmitted (read (path.step step)).1 (read (path.step step)).2)
    coordinate maps tangents initial finish inside tangentBounds displacementBounds remainderBounds tangent_le
    displacement remainder ((firstPrograms.get source.1).get source.2)
    (RationalForm.coefficient forms ((firstCurves.get source.1).get source.2)
      ((firstDifferentials.get source.1).get source.2)) (firstAdmitted source.1 source.2)
    (fun step time lower upper => RationalForm.coefficient_of_point_scaled_tangent forms
      ((firstDifferentials.get source.1).get source.2)
      ((lastDifferentials.get (read (path.step step)).1).get (read (path.step step)).2)
      (maps step time) time (tangents step time) (points step time lower upper) (tangent step time lower upper))
    firstEndpoint lastEndpoint stages (firstObservations source.1 source.2)
    (fun step => lastObservations (read (path.step step)).1 (read (path.step step)).2) fold

/-- Compare independently sewn banks through genuine path refinements of their outer curves.

Each position in the first original outer word has a path of original occurrences
from the second bank. The exact flattened occurrence identity retains order and
multiplicity. The path clocks, original points and scaled tangents derive the
side comparisons; incidence and opposite-side geometry sew both original banks.
Both retained aggregate parents, side observations, observed row folds and outer
outputs are consumed as supplied. A common geometric refinement is needed when
neither original outer word directly refines the other.
-/
def compare_sewn_refinement {firstVertexCount firstCount lastVertexCount lastCount : Nat}
    (firstCells : VectorData (IndexedQuadrilateral firstVertexCount) firstCount)
    (lastCells : VectorData (IndexedQuadrilateral lastVertexCount) lastCount)
    {firstAreas : VectorData CachedProgram firstCount}
    {lastAreas : VectorData CachedProgram lastCount}
    {firstPrograms : VectorData (VectorData RefinementProgram 4) firstCount}
    {lastPrograms : VectorData (VectorData RefinementProgram 4) lastCount}
    {firstLocals : Bank firstAreas firstPrograms} {lastLocals : Bank lastAreas lastPrograms}
    {firstIndices : List (Fin firstCount)} {lastIndices : List (Fin lastCount)}
    (first : SumComparison firstLocals firstIndices) (last : SumComparison lastLocals lastIndices)
    (forms : VectorData (RationalFunction 2) 2)
    (firstCurves : VectorData (VectorData RationalCurve 4) firstCount)
    (lastCurves : VectorData (VectorData RationalCurve 4) lastCount)
    (firstDifferentials : Differentials firstCurves) (lastDifferentials : Differentials lastCurves)
    (firstAdmitted : ∀ cell side, ((firstPrograms.get cell).get side).Admits
      (RationalForm.coefficient forms ((firstCurves.get cell).get side) ((firstDifferentials.get cell).get side)))
    (lastAdmitted : ∀ cell side, ((lastPrograms.get cell).get side).Admits
      (RationalForm.coefficient forms ((lastCurves.get cell).get side) ((lastDifferentials.get cell).get side)))
    (firstObservations : ∀ cell side, ((firstPrograms.get cell).get side).Observation)
    (lastObservations : ∀ cell side, ((lastPrograms.get cell).get side).Observation)
    (firstHeads : VectorData (VectorData CoherentNamed 4) firstCount)
    (lastHeads : VectorData (VectorData CoherentNamed 4) lastCount)
    (firstHeadOriginal : ∀ cell side, (firstHeads.get cell).get side = ((firstPrograms.get cell).get side).output)
    (lastHeadOriginal : ∀ cell side, (lastHeads.get cell).get side = ((lastPrograms.get cell).get side).output)
    (firstOuter : List (Fin firstCount × Fin 4)) (lastOuter : List (Fin lastCount × Fin 4))
    (firstPairs : List ((Fin firstCount × Fin 4) × (Fin firstCount × Fin 4)))
    (lastPairs : List ((Fin lastCount × Fin 4) × (Fin lastCount × Fin 4)))
    (firstIncidence : List.Perm (occurrences firstCells firstIndices)
      (firstOuter ++ firstPairs.flatMap (fun pair => [pair.1, pair.2])))
    (lastIncidence : List.Perm (occurrences lastCells lastIndices)
      (lastOuter ++ lastPairs.flatMap (fun pair => [pair.1, pair.2])))
    (firstOpposite : ∀ pair ∈ firstPairs, Opposite firstCells firstCurves firstDifferentials pair)
    (lastOpposite : ∀ pair ∈ lastPairs, Opposite lastCells lastCurves lastDifferentials pair)
    (firstOutput lastOutput : CoherentNamed)
    (firstOutputOriginal : firstOutput = RefinementProgram.outputSum (firstOuter.map (occurrenceProgram firstPrograms)))
    (lastOutputOriginal : lastOutput = RefinementProgram.outputSum (lastOuter.map (occurrenceProgram lastPrograms)))
    {Point : Type u} {Step : Point → Point → Type v} {Included : Point → Prop}
    (starts : Fin firstOuter.length → Point) (vertices : Fin firstOuter.length → List Point)
    (paths : ∀ index, Data.List.Path Step Included (starts index) (vertices index))
    (read : Fin firstOuter.length → ∀ {a b}, Step a b → Fin lastCount × Fin 4)
    (wordOriginal : lastOuter = (List.ofFn (fun index : Fin firstOuter.length => index)).flatMap
      (fun index => (paths index).readSteps (read index)))
    (coordinate : Fin firstOuter.length → Point → Rational)
    (maps tangents : ∀ index, Fin (vertices index).length → Rational → Rational)
    (initial : ∀ index step, maps index step 0 = coordinate index ((paths index).sourceIndex step))
    (finish : ∀ index step, maps index step 1 = coordinate index ((paths index).targetIndex step))
    (inside : ∀ index step time, 0 ≤ time → time ≤ 1 → 0 ≤ maps index step time ∧ maps index step time ≤ 1)
    (tangentBounds displacementBounds remainderBounds : ∀ index, Fin (vertices index).length → Rational)
    (tangent_le : ∀ index step time, 0 ≤ time → time ≤ 1 →
      (tangents index step time) ^ 2 ≤ tangentBounds index step)
    (displacement : ∀ index step x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (maps index step x - maps index step y) ^ 2 ≤ displacementBounds index step * (x - y) ^ 2)
    (remainder : ∀ index step x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (maps index step x - maps index step y - tangents index step y * (x - y)) ^ 2 ≤
        remainderBounds index step * (x - y) ^ 4)
    (points : ∀ index step time, 0 ≤ time → time ≤ 1 →
      let target := read index ((paths index).step step)
      let source := firstOuter[index.val]'index.isLt
      ((lastCurves.get target.1).get target.2).point time =
        ((firstCurves.get source.1).get source.2).point (maps index step time))
    (tangent : ∀ index step time, 0 ≤ time → time ≤ 1 →
      let target := read index ((paths index).step step)
      let source := firstOuter[index.val]'index.isLt
      ((lastDifferentials.get target.1).get target.2).tangent time =
        ((firstDifferentials.get source.1).get source.2).tangent (maps index step time) *
          (⟨tangents index step time, 0⟩ : Canonical))
    (firstEndpoint : ∀ index, coordinate index (starts index) = 0)
    (lastEndpoint : ∀ index, coordinate index (paths index).terminal = 1)
    (stages : ∀ (index : Fin firstOuter.length) depth, RefinementProgram.PrimitiveStage
      (occurrenceProgram firstPrograms (firstOuter[index.val]'index.isLt)) depth)
    (folds : ∀ index, Coherent.Additive.Sum.ObservedFold
      (fun step => (lastObservations (read index ((paths index).step step)).1
        (read index ((paths index).step step)).2).output)
      (fun step => (lastObservations (read index ((paths index).step step)).1
        (read index ((paths index).step step)).2).geometric) (paths index).positions) :
    (retainedFirst : {value : SumComparison firstLocals firstIndices // value = first}) ×
      (retainedLast : {value : SumComparison lastLocals lastIndices // value = last}) ×
        Equivalence.NamedEquivalent retainedFirst.val.area.name retainedLast.val.area.name := by
  let source : Fin firstOuter.length → RefinementProgram :=
    fun index => occurrenceProgram firstPrograms (firstOuter[index.val]'index.isLt)
  let cells := fun index => (paths index).readSteps (read index)
  let target := occurrenceProgram lastPrograms
  let sourceHeads := fun (index : Fin firstOuter.length) => (firstObservations (firstOuter[index.val]'index.isLt).1
    (firstOuter[index.val]'index.isLt).2).output
  let targetHeads := fun (occurrence : Fin lastCount × Fin 4) => (lastObservations occurrence.1 occurrence.2).output
  let word := List.ofFn (fun index : Fin firstOuter.length => index)
  have sourceWord : word.map source = firstOuter.map (occurrenceProgram firstPrograms) := by
    change (List.ofFn (fun index : Fin firstOuter.length => index)).map source = _
    rewrite [Data.List.OfFn.Basic.map_ofFn]
    exact (Data.List.OfFn.Basic.map_ofFn
      (function := fun index : Fin firstOuter.length => firstOuter[index.val]'index.isLt)
      (transform := occurrenceProgram firstPrograms)).symm.trans
        (congrArg (List.map (occurrenceProgram firstPrograms)) (Data.List.OfFn.Basic.ofFn_getElem firstOuter))
  have targetWord : word.flatMap cells = lastOuter := wordOriginal.symm
  have rowOriginal (index : Fin firstOuter.length) : (folds index).value =
      RefinementProgram.outputSum ((cells index).map target) := by
    have readback := RefinementProgram.observedFold_output
      (fun step => target (read index ((paths index).step step)))
      (fun step => lastObservations (read index ((paths index).step step)).1
        (read index ((paths index).step step)).2) (paths index).positions (folds index)
    have same := (paths index).map_positions (fun step => target (read index step))
    have mapped := (paths index).map_readSteps (read index) target
    exact readback.trans (congrArg RefinementProgram.outputSum (same.trans mapped.symm))
  have rowCompared (index : Fin firstOuter.length) : Equivalence.NamedEquivalent
      (sourceHeads index).name (folds index).value.name := by
    let original := firstOuter[index.val]'index.isLt
    exact RefinementProgram.path_whole_output_equivalent_ofObservedFold (paths index)
      (fun step => target (read index step))
      (fun step => let occ := read index step
        RationalForm.coefficient forms ((lastCurves.get occ.1).get occ.2)
          ((lastDifferentials.get occ.1).get occ.2))
      (fun step => lastAdmitted (read index ((paths index).step step)).1
        (read index ((paths index).step step)).2)
      (coordinate index) (maps index) (tangents index) (initial index) (finish index) (inside index)
      (tangentBounds index) (displacementBounds index) (remainderBounds index)
      (tangent_le index) (displacement index) (remainder index) (source index)
      (RationalForm.coefficient forms ((firstCurves.get original.1).get original.2)
        ((firstDifferentials.get original.1).get original.2))
      (firstAdmitted original.1 original.2)
      (fun step time lower upper => RationalForm.coefficient_of_point_scaled_tangent forms
        ((firstDifferentials.get original.1).get original.2)
        ((lastDifferentials.get (read index ((paths index).step step)).1).get
          (read index ((paths index).step step)).2)
        (maps index step time) time (tangents index step time)
        (points index step time lower upper) (tangent index step time lower upper))
      (firstEndpoint index) (lastEndpoint index) (stages index)
      (firstObservations original.1 original.2)
      (fun step => lastObservations (read index ((paths index).step step)).1
        (read index ((paths index).step step)).2) (folds index)
  have sourceOriginal : firstOutput = RefinementProgram.outputSum (word.map source) :=
    firstOutputOriginal.trans (congrArg RefinementProgram.outputSum sourceWord).symm
  have targetOriginal : lastOutput = RefinementProgram.outputSum ((word.flatMap cells).map target) :=
    lastOutputOriginal.trans (congrArg (fun list => RefinementProgram.outputSum (list.map target)) targetWord).symm
  let compared := RefinementProgram.outputSum_flatMap_compare_ofObservations source cells target sourceHeads targetHeads
    (fun index => (firstObservations (firstOuter[index.val]'index.isLt).1
      (firstOuter[index.val]'index.isLt).2).output_original)
    (fun occurrence => (lastObservations occurrence.1 occurrence.2).output_original)
    (fun index => (folds index).value) rowOriginal rowCompared word firstOutput lastOutput sourceOriginal targetOriginal
  have original := RefinementProgram.outputSum_flatMap_compare_ofObservations_original source cells target
    sourceHeads targetHeads (fun index => (firstObservations (firstOuter[index.val]'index.isLt).1
      (firstOuter[index.val]'index.isLt).2).output_original)
    (fun occurrence => (lastObservations occurrence.1 occurrence.2).output_original)
    (fun index => (folds index).value) rowOriginal rowCompared word firstOutput lastOutput sourceOriginal targetOriginal
  have boundary : Equivalence.NamedEquivalent firstOutput.name lastOutput.name :=
    Eq.ndrec (motive := fun head : CoherentNamed => Equivalence.NamedEquivalent head.name lastOutput.name)
      (Eq.ndrec (motive := fun head : CoherentNamed => Equivalence.NamedEquivalent compared.first.name head.name)
        compared.equivalent original.2) original.1
  have firstSewn := sewn firstCells first forms firstCurves firstDifferentials firstAdmitted
    firstHeads firstHeadOriginal
    firstOuter firstPairs firstIncidence firstOpposite firstOutput firstOutputOriginal
  have lastSewn := sewn lastCells last forms lastCurves lastDifferentials lastAdmitted
    lastHeads lastHeadOriginal
    lastOuter lastPairs lastIncidence lastOpposite lastOutput lastOutputOriginal
  exact ⟨⟨first, rfl⟩, ⟨last, rfl⟩, firstSewn.trans (boundary.trans lastSewn.symm)⟩

/-- Compare independently sewn banks through actual reversed outer-path refinements.

The target outer occurrence word flattens the reversed source occurrence word,
with the original step order retained inside every descending path. The
independent whole outputs, observations, row folds and aggregate owners are
adopted directly, and each source clock runs from one to zero.
-/
def compare_sewn_reversed_refinement {firstVertexCount firstCount lastVertexCount lastCount : Nat}
    (firstCells : VectorData (IndexedQuadrilateral firstVertexCount) firstCount)
    (lastCells : VectorData (IndexedQuadrilateral lastVertexCount) lastCount)
    {firstAreas : VectorData CachedProgram firstCount}
    {lastAreas : VectorData CachedProgram lastCount}
    {firstPrograms : VectorData (VectorData RefinementProgram 4) firstCount}
    {lastPrograms : VectorData (VectorData RefinementProgram 4) lastCount}
    {firstLocals : Bank firstAreas firstPrograms} {lastLocals : Bank lastAreas lastPrograms}
    {firstIndices : List (Fin firstCount)} {lastIndices : List (Fin lastCount)}
    (first : SumComparison firstLocals firstIndices) (last : SumComparison lastLocals lastIndices)
    (forms : VectorData (RationalFunction 2) 2)
    (firstCurves : VectorData (VectorData RationalCurve 4) firstCount)
    (lastCurves : VectorData (VectorData RationalCurve 4) lastCount)
    (firstDifferentials : Differentials firstCurves) (lastDifferentials : Differentials lastCurves)
    (firstAdmitted : ∀ cell side, ((firstPrograms.get cell).get side).Admits
      (RationalForm.coefficient forms ((firstCurves.get cell).get side) ((firstDifferentials.get cell).get side)))
    (lastAdmitted : ∀ cell side, ((lastPrograms.get cell).get side).Admits
      (RationalForm.coefficient forms ((lastCurves.get cell).get side) ((lastDifferentials.get cell).get side)))
    (firstObservations : ∀ cell side, ((firstPrograms.get cell).get side).Observation)
    (lastObservations : ∀ cell side, ((lastPrograms.get cell).get side).Observation)
    (firstHeads : VectorData (VectorData CoherentNamed 4) firstCount)
    (lastHeads : VectorData (VectorData CoherentNamed 4) lastCount)
    (firstHeadOriginal : ∀ cell side, (firstHeads.get cell).get side = ((firstPrograms.get cell).get side).output)
    (lastHeadOriginal : ∀ cell side, (lastHeads.get cell).get side = ((lastPrograms.get cell).get side).output)
    (firstOuter : List (Fin firstCount × Fin 4)) (lastOuter : List (Fin lastCount × Fin 4))
    (firstPairs : List ((Fin firstCount × Fin 4) × (Fin firstCount × Fin 4)))
    (lastPairs : List ((Fin lastCount × Fin 4) × (Fin lastCount × Fin 4)))
    (firstIncidence : List.Perm (occurrences firstCells firstIndices)
      (firstOuter ++ firstPairs.flatMap (fun pair => [pair.1, pair.2])))
    (lastIncidence : List.Perm (occurrences lastCells lastIndices)
      (lastOuter ++ lastPairs.flatMap (fun pair => [pair.1, pair.2])))
    (firstOpposite : ∀ pair ∈ firstPairs, Opposite firstCells firstCurves firstDifferentials pair)
    (lastOpposite : ∀ pair ∈ lastPairs, Opposite lastCells lastCurves lastDifferentials pair)
    (firstOutput lastOutput : CoherentNamed)
    (firstOutputOriginal : firstOutput = RefinementProgram.outputSum (firstOuter.map (occurrenceProgram firstPrograms)))
    (lastOutputOriginal : lastOutput = RefinementProgram.outputSum (lastOuter.map (occurrenceProgram lastPrograms)))
    {Point : Type u} {Step : Point → Point → Type v} {Included : Point → Prop}
    (starts : Fin firstOuter.length → Point) (vertices : Fin firstOuter.length → List Point)
    (paths : ∀ index, Data.List.Path Step Included (starts index) (vertices index))
    (read : Fin firstOuter.length → ∀ {a b}, Step a b → Fin lastCount × Fin 4)
    (wordOriginal : lastOuter = (List.ofFn (fun index : Fin firstOuter.length => index)).reverse.flatMap
      (fun index => (paths index).readSteps (read index)))
    (coordinate : Fin firstOuter.length → Point → Rational)
    (maps tangents : ∀ index, Fin (vertices index).length → Rational → Rational)
    (initial : ∀ index step, maps index step 0 = coordinate index ((paths index).sourceIndex step))
    (finish : ∀ index step, maps index step 1 = coordinate index ((paths index).targetIndex step))
    (inside : ∀ index step time, 0 ≤ time → time ≤ 1 → 0 ≤ maps index step time ∧ maps index step time ≤ 1)
    (tangentBounds displacementBounds remainderBounds : ∀ index, Fin (vertices index).length → Rational)
    (tangent_le : ∀ index step time, 0 ≤ time → time ≤ 1 →
      (tangents index step time) ^ 2 ≤ tangentBounds index step)
    (displacement : ∀ index step x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (maps index step x - maps index step y) ^ 2 ≤ displacementBounds index step * (x - y) ^ 2)
    (remainder : ∀ index step x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (maps index step x - maps index step y - tangents index step y * (x - y)) ^ 2 ≤
        remainderBounds index step * (x - y) ^ 4)
    (points : ∀ index step time, 0 ≤ time → time ≤ 1 →
      let target := read index ((paths index).step step)
      let source := firstOuter[index.val]'index.isLt
      ((lastCurves.get target.1).get target.2).point time =
        ((firstCurves.get source.1).get source.2).point (maps index step time))
    (tangent : ∀ index step time, 0 ≤ time → time ≤ 1 →
      let target := read index ((paths index).step step)
      let source := firstOuter[index.val]'index.isLt
      ((lastDifferentials.get target.1).get target.2).tangent time =
        ((firstDifferentials.get source.1).get source.2).tangent (maps index step time) *
          (⟨tangents index step time, 0⟩ : Canonical))
    (firstEndpoint : ∀ index, coordinate index (starts index) = 1)
    (lastEndpoint : ∀ index, coordinate index (paths index).terminal = 0)
    (stages : ∀ (index : Fin firstOuter.length) depth, RefinementProgram.PrimitiveStage
      (occurrenceProgram firstPrograms (firstOuter[index.val]'index.isLt)) depth)
    (folds : ∀ index, Coherent.Additive.Sum.ObservedFold
      (fun step => (lastObservations (read index ((paths index).step step)).1
        (read index ((paths index).step step)).2).output)
      (fun step => (lastObservations (read index ((paths index).step step)).1
        (read index ((paths index).step step)).2).geometric) (paths index).positions) :
    (retainedFirst : {value : SumComparison firstLocals firstIndices // value = first}) ×
      (retainedLast : {value : SumComparison lastLocals lastIndices // value = last}) ×
        Equivalence.NamedEquivalent retainedLast.val.area.name (CoherentNamed.neg retainedFirst.val.area).name := by
  let source : Fin firstOuter.length → RefinementProgram :=
    fun index => occurrenceProgram firstPrograms (firstOuter[index.val]'index.isLt)
  let cells := fun index => (paths index).readSteps (read index)
  let target := occurrenceProgram lastPrograms
  let sourceHeads := fun (index : Fin firstOuter.length) =>
    (firstObservations (firstOuter[index.val]'index.isLt).1 (firstOuter[index.val]'index.isLt).2).output
  let sourceViews := fun (index : Fin firstOuter.length) =>
    (firstObservations (firstOuter[index.val]'index.isLt).1 (firstOuter[index.val]'index.isLt).2).geometric
  let sourceComparison := fun (index : Fin firstOuter.length) =>
    (firstObservations (firstOuter[index.val]'index.isLt).1 (firstOuter[index.val]'index.isLt).2).comparison
  let targetHeads := fun (occurrence : Fin lastCount × Fin 4) => (lastObservations occurrence.1 occurrence.2).output
  let targetViews := fun (occurrence : Fin lastCount × Fin 4) => (lastObservations occurrence.1 occurrence.2).geometric
  let word := List.ofFn (fun index : Fin firstOuter.length => index)
  let backward := word.reverse
  have sourceHeadOriginal (index : Fin firstOuter.length) : sourceHeads index = (source index).output :=
    (firstObservations (firstOuter[index.val]'index.isLt).1 (firstOuter[index.val]'index.isLt).2).output_original
  have targetHeadOriginal (occurrence : Fin lastCount × Fin 4) : targetHeads occurrence = (target occurrence).output :=
    (lastObservations occurrence.1 occurrence.2).output_original
  have sourceWord : word.map source = firstOuter.map (occurrenceProgram firstPrograms) := by
    change (List.ofFn (fun index : Fin firstOuter.length => index)).map source = _
    rewrite [Data.List.OfFn.Basic.map_ofFn]
    exact (Data.List.OfFn.Basic.map_ofFn
      (function := fun index : Fin firstOuter.length => firstOuter[index.val]'index.isLt)
      (transform := occurrenceProgram firstPrograms)).symm.trans
        (congrArg (List.map (occurrenceProgram firstPrograms)) (Data.List.OfFn.Basic.ofFn_getElem firstOuter))
  have sourceOutputOriginal : firstOutput = RefinementProgram.outputSum (word.map source) :=
    firstOutputOriginal.trans (congrArg RefinementProgram.outputSum sourceWord).symm
  have sourceHeadsOriginal : firstOutput = Sum.sumList (word.map sourceHeads) :=
    sourceOutputOriginal.trans
      (RefinementProgram.OutputSumComparison.headWord_original source sourceHeads sourceHeadOriginal word).symm
  have targetWord : backward.flatMap cells = lastOuter := wordOriginal.symm
  have targetOutputOriginal : lastOutput = RefinementProgram.outputSum ((backward.flatMap cells).map target) :=
    lastOutputOriginal.trans
      (congrArg (fun list => RefinementProgram.outputSum (list.map target)) targetWord).symm
  have targetHeadsOriginal : lastOutput = Sum.sumList ((backward.flatMap cells).map targetHeads) :=
    targetOutputOriginal.trans
      (RefinementProgram.OutputSumComparison.headWord_original target targetHeads targetHeadOriginal _).symm
  have rowHeads (index : Fin firstOuter.length) :
      (paths index).positions.map (fun step => targetHeads (read index ((paths index).step step))) =
        (cells index).map targetHeads :=
    ((paths index).map_positions (fun step => targetHeads (read index step))).trans
      ((paths index).map_readSteps (read index) targetHeads).symm
  have rowViews (index : Fin firstOuter.length) :
      (paths index).positions.map (fun step => targetViews (read index ((paths index).step step))) =
        (cells index).map targetViews :=
    ((paths index).map_positions (fun step => targetViews (read index step))).trans
      ((paths index).map_readSteps (read index) targetViews).symm
  let savedFolds : DependentVector (fun index : Fin firstOuter.length =>
      Sum.ObservedFold
        (fun step => (lastObservations (read index ((paths index).step step)).1
          (read index ((paths index).step step)).2).output)
        (fun step => (lastObservations (read index ((paths index).step step)).1
          (read index ((paths index).step step)).2).geometric) (paths index).positions) :=
    DependentVector.ofFn folds
  let adopted (index : Fin firstOuter.length) : Sum.ObservedFold targetHeads targetViews (cells index) :=
    let retained := savedFolds.get index
    ⟨retained.value, retained.geometric, retained.relation,
      retained.value_eq.trans (congrArg Sum.sumList (rowHeads index)),
      retained.geometric_eq.trans (congrArg Sum.geometricList (rowViews index))⟩
  let locals : DependentVector (fun index : Fin firstOuter.length =>
      Sum.ObservedFold targetHeads targetViews (cells index)) := DependentVector.ofFn adopted
  let rows := fun index : Fin firstOuter.length => (locals.get index).value
  have rowOutput (index : Fin firstOuter.length) : rows index = (savedFolds.get index).value :=
    congrArg (fun value : Sum.ObservedFold targetHeads targetViews (cells index) => value.value)
      (DependentVector.ofFn_get adopted index)
  have rowComparison (index : Fin firstOuter.length) :
      Equivalence.NamedEquivalent (CoherentNamed.neg (sourceHeads index)).name (rows index).name := by
    rewrite [rowOutput index]
    exact compare_reversed_row firstPrograms lastPrograms firstCurves lastCurves
      firstDifferentials lastDifferentials forms (firstOuter[index.val]'index.isLt)
      (paths index) (read index) firstAdmitted lastAdmitted (coordinate index) (maps index) (tangents index)
      (initial index) (finish index) (inside index) (tangentBounds index) (displacementBounds index)
      (remainderBounds index) (tangent_le index) (displacement index) (remainder index) (points index)
      (tangent index) (firstEndpoint index) (lastEndpoint index) (stages index)
      firstObservations lastObservations (savedFolds.get index)
  let grouped := Sum.sumList (backward.map rows)
  have groupedComparison : Equivalence.NamedEquivalent lastOutput.name grouped.name :=
    Sum.observed_groups cells targetHeads targetViews locals backward lastOutput grouped targetHeadsOriginal rfl
  let reverseSource := Sum.observedFold sourceHeads sourceViews sourceComparison backward
  let forwardView := Sum.geometricList (word.map sourceViews)
  have forwardComparison : Equivalence.NamedEquivalent firstOutput.name forwardView.toApproximation.toNamed :=
    Sum.equivalent_geometric_ofHeadComparisons sourceHeads sourceViews sourceComparison word
      firstOutput forwardView sourceHeadsOriginal rfl
  have sourceReordered : Equivalence.NamedEquivalent firstOutput.name reverseSource.value.name :=
    Sum.reordering_ofComparisons sourceHeads sourceViews (Purelib.Data.List.Permutation.reverse word)
      firstOutput reverseSource.value forwardView reverseSource.geometric sourceHeadsOriginal
      reverseSource.value_eq rfl reverseSource.geometric_eq forwardComparison reverseSource.relation
  let factor := CoherentNamed.Coherence.exact (-1)
  have scaledRow (index : Fin firstOuter.length) : Equivalence.NamedEquivalent (rows index).name
      (CoherentNamed.mul factor (sourceHeads index)).name :=
    (rowComparison index).symm.trans
      (Arithmetic.Mul.coherentMul_minus_one_left (sourceHeads index)).symm
  have groupedScaled : Equivalence.NamedEquivalent grouped.name (CoherentNamed.mul factor reverseSource.value).name :=
    Sum.scaled_ofObservations sourceHeads rows factor scaledRow backward reverseSource.value grouped
      reverseSource.value_eq rfl
  have boundary : Equivalence.NamedEquivalent lastOutput.name (CoherentNamed.neg firstOutput).name :=
    groupedComparison.trans (groupedScaled.trans
      ((Arithmetic.Mul.coherentMul_minus_one_left reverseSource.value).trans
        (coherentNeg_respects reverseSource.value firstOutput sourceReordered.symm)))
  have firstSewn := sewn firstCells first forms firstCurves firstDifferentials firstAdmitted
    firstHeads firstHeadOriginal firstOuter firstPairs firstIncidence firstOpposite firstOutput firstOutputOriginal
  have lastSewn := sewn lastCells last forms lastCurves lastDifferentials lastAdmitted
    lastHeads lastHeadOriginal lastOuter lastPairs lastIncidence lastOpposite lastOutput lastOutputOriginal
  exact ⟨⟨first, rfl⟩, ⟨last, rfl⟩, lastSewn.trans
    (boundary.trans (coherentNeg_respects firstOutput first.area firstSewn.symm))⟩

end SewnPathComparison

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.SourceComparison
