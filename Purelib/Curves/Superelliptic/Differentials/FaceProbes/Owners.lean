module

public import Purelib.Curves.Superelliptic.Sheets.Owners
import Purelib.RootIsolation.Power.MeshCoords.Evaluation.Probes.Bounds
public import Purelib.RootIsolation.Power.MeshCoords.Evaluation.Probes
import Purelib.RootIsolation.Power.MeshCoords.Images
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric

/-! # The original affine owners of the saved ordinary probes -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.ProbeQueries

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational (Box)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Geometric (GeometricApproximation)
open Name.Coherent (CoherentNamed)
open Name.Coherent.CoherentNamed
open Purelib.Curves.Superelliptic (Curve)
open Purelib.Polynomial
open Purelib.Polynomial.Approximation.Gaussian

variable {degree : Nat.Positive.RootDegree} {curve : Curve degree.value} {ambient : Box}
  {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial ambient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {count : Nat}

/-- Read the exact original affine probe from the input of the first saved sheet query. -/
public def affinePoint (queries : ProbeQueries mesh coordinates count) (probe : Fin count) : Canonical :=
  (queries.get probe ⟨0, degree.positive⟩).input.sample 0

/-- Every original sheet query reads the same exact base probe at every stage. -/
public theorem affinePoint_read (queries : ProbeQueries mesh coordinates count) (probe : Fin count)
    (sheet : Fin degree.value) (stage : Nat) :
    (queries.get probe sheet).input.sample stage = queries.affinePoint probe :=
  (queries.input_sample probe sheet stage).trans (queries.input_sample probe ⟨0, degree.positive⟩ 0).symm

/-- The original region's positive polynomial bound applies at the actual affine probe. -/
public theorem affinePoint_nonzero (queries : ProbeQueries mesh coordinates count) (probe : Fin count) :
    curve.polynomial.eval (queries.affinePoint probe) ≠ 0 := by
  let query := queries.get probe ⟨0, degree.positive⟩
  have inside := budget.leaf_contains (coordinates.leaf mesh (Coordinates.firstRow mesh coordinates)).1.property
    (query.input_inside 0)
  have lower := clearance.positive.trans_le (clearance.lower (query.input.sample 0) inside)
  intro zero
  change curve.polynomial.eval (query.input.sample 0) = 0 at zero
  rw [zero, Gaussian.Norm.Basic.normSq_zero] at lower
  exact (lt_irrefl _ lower).elim

/-- Name the same saved physical probe reading at its original sheet index. -/
public def affineSheetReading (queries : ProbeQueries mesh coordinates count) (probe : Fin count)
    (sheet : Fin degree.value) : CoherentNamed :=
  CoherentNamed.ofApproximation (queries.get probe sheet).geometric.toApproximation

/-- The saved sheet name is the name of the same unmodified geometric sampler. -/
public theorem affineSheetReading_name (queries : ProbeQueries mesh coordinates count) (probe : Fin count)
    (sheet : Fin degree.value) :
    (queries.affineSheetReading probe sheet).name = (queries.get probe sheet).geometric.toApproximation.toNamed := (rfl)

/-- The actual probe sheet name satisfies the curve equation above the same exact affine point. -/
public def affineSheetReading_equation (queries : ProbeQueries mesh coordinates count) (probe : Fin count)
    (sheet : Fin degree.value) :
    NamedEquivalent (Name.Coherent.Power.positivePower (queries.affineSheetReading probe sheet)
      (degree.value - 1)).name (Coherence.exact (curve.polynomial.eval (queries.affinePoint probe))).name := by
  let query := queries.get probe sheet
  let point := queries.affinePoint probe
  let exactInput := Coherence.exact point
  let zero := Coherence.exact 0
  let constant := GeometricApproximation.exact point
  have sameInputs := Sequence.Equivalence.approximationEquivalentOfSamplesEq
    query.input.toApproximation constant.toApproximation (queries.affinePoint_read probe sheet)
  have inputs : NamedEquivalent (CoherentNamed.ofApproximation query.input.toApproximation).name exactInput.name :=
    (Sequence.Name.Equivalence.approximationEquivalent_toNamed sameInputs).trans
      (Evaluation.Geometric.exact_equivalent point).symm
  have radicands := Evaluation.Horner.horner_respects
    (CoherentNamed.ofApproximation query.input.toApproximation) exactInput zero zero inputs
    (NamedEquivalent.refl _) curve.polynomial.coeffs
  have eqImg := query.image_equation
  rw [query.image_eq] at eqImg
  exact eqImg.trans
    (radicands.trans (Evaluation.Horner.polynomialEval_exact curve.polynomial point))

/-- The physical probe sheets have distinct original coherent names, by the saved positive box gap. -/
public theorem affineSheetReading_distinct (queries : ProbeQueries mesh coordinates count)
    (bounds : Evaluations.Bounds mesh coordinates) (probe : Fin count)
    (first last : Fin degree.value) (different : first ≠ last) :
    NamedEquivalent (queries.affineSheetReading probe first).name
      (queries.affineSheetReading probe last).name → False := by
  let a := (queries.get probe first).geometric
  let b := (queries.get probe last).geometric
  have apart (stage : Nat) : bounds.separation ≤ normSq (a.sample stage - b.sample stage) := by
    by_cases before : first < last
    · exact queries.sample_separated bounds probe stage first last before
    · have reversed : last < first :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_gt before) (fun same => different (Fin.ext same.symm))
      exact (queries.sample_separated bounds probe stage last first reversed).trans_eq
        (Gaussian.Norm.Bounds.normSq_sub_symm _ _)
  let tail := GeometricApproximation.ApartTail.ofLower (a.sub b) 0 bounds.separation bounds.separation_positive
    (fun stage => (apart (max 0 stage)).trans_eq (congrArg normSq (a.sub_sample b (max 0 stage))).symm)
  intro same
  exact tail.not_equivalent (GeometricApproximation.equivalent_of_named a b same)

/-- Select the original affine fibre owners of this saved geometric probe.

The complete original isolation is shared across the same ordered
probe names. The actual names and curve equation determine every
localization, with the original probe's exact base held fixed.
-/
public def prepareAffineOwners (queries : ProbeQueries mesh coordinates count) (probe : Fin count) :
    curve.FibreOwners (queries.affinePoint probe) (queries.affinePoint_nonzero probe)
      (queries.affineSheetReading probe) :=
  Curve.FibreOwners.ofReadings curve (queries.affinePoint probe) (queries.affinePoint_nonzero probe)
    (queries.affineSheetReading probe) (queries.affineSheetReading_equation probe)

/-- The saved physical probe labels match the complete original affine fibre bijectively. -/
public def affineOwnerMatching (queries : ProbeQueries mesh coordinates count)
    (bounds : Evaluations.Bounds mesh coordinates) (probe : Fin count)
    (owners : curve.FibreOwners (queries.affinePoint probe) (queries.affinePoint_nonzero probe)
      (queries.affineSheetReading probe)) : Data.Fin.Bijection degree.value degree.value :=
  owners.matching (queries.affineSheetReading_distinct bounds probe)

/-- The matched original affine sheet reads precisely the original saved probe name. -/
public def affineOwnerMatching_read (queries : ProbeQueries mesh coordinates count)
    (bounds : Evaluations.Bounds mesh coordinates) (probe : Fin count)
    (owners : curve.FibreOwners (queries.affinePoint probe) (queries.affinePoint_nonzero probe)
      (queries.affineSheetReading probe)) (sheet : Fin degree.value) :
    NamedEquivalent (queries.affineSheetReading probe sheet).name
      (curve.sheetValues (queries.affinePoint probe) (queries.affinePoint_nonzero probe)
        ((queries.affineOwnerMatching bounds probe owners).forward sheet)).value.name := by
  have same := owners.matching_forward (queries.affineSheetReading_distinct bounds probe) sheet
  exact (owners.sheetEquivalent sheet).transport rfl (congrArg (fun index =>
    (curve.sheetValues (queries.affinePoint probe) (queries.affinePoint_nonzero probe) index).value.name) same.symm)

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.ProbeQueries
