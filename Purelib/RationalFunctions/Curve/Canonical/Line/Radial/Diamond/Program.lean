module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Pairing
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Program
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Bijection
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.RationalFunctions.Curve.Turning.Program

/-!
# Admitted programs on the actual paired matrix-image cells

The same original geometric occurrence map determines the actual target
side and bounded interval. Its independently derived endpoint readbacks
feed the original radial coefficient and finite primitive comparison.
Both supplied Prepared banks, programs and whole-cell admissions are
retained; winding or a desired period equality supplies no premise.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List
open Purelib.Data.List.Bijection (ListBijection)
open Purelib.Data.List.OfFn.Basic (map_ofFn)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Projective.Homography
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- Original prepared subcells retain their curve, side and bounded partition-occurrence parents. -/
abbrev PreparationBank (vertices : VectorData Canonical 4) (actual : PartitionBank vertices)
    (curves : VectorData RationalCurve 4) :=
  DependentVector (fun side : Quadrant => DependentVector (fun position : Fin (actual.get side).count =>
    Prepared (curves side) (cellAt (actual.get side) position).lower (cellAt (actual.get side) position).upper))

/-- Projected preparation caches retain the same original curve, matrix and bounded source interval. -/
abbrev ProjectedPreparationBank (vertices : VectorData Canonical 4) (actual : PartitionBank vertices)
    (curves : VectorData RationalCurve 4) (maps : ParameterBank vertices actual) :=
  DependentVector (fun side : Quadrant => DependentVector (fun position : Fin (actual.get side).count =>
    Prepared (project (curves side) ((maps.get side) position))
      (cellAt (actual.get side) position).lower (cellAt (actual.get side) position).upper))

/-- Original programs retain their same side and bounded partition-cell parents. -/
abbrev ProgramBank (vertices : VectorData Canonical 4) (actual : PartitionBank vertices) :=
  DependentVector (fun side : Quadrant => VectorData RefinementProgram (actual.get side).count)

/-- Scalar floor caches retain their same original side and bounded partition-cell parents. -/
abbrev FloorBank (vertices : VectorData Canonical 4) (actual : PartitionBank vertices) :=
  DependentVector (fun side : Quadrant => VectorData Rational (actual.get side).count)

/-- Genuine original admissions compare each source cell with its actual geometrically paired canonical occurrence.

Both endpoints of the canonical preparation come from the same original
target partition cell. The actual geometric locator derives their
homography readbacks. Positive radial scaling and the original quotient
tangent bounds then pay the operational program comparison; no endpoint,
turn, sample or period equality is assumed.
-/
def paired_output_equivalent (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ side, vertices side = imageVertices map.matrix side)
    (inverseOriginal : ∀ side, preimages side = imageVertices inverse.matrix side)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages)
    (selected : QuadrantBank vertices sources) (maps : ParameterBank vertices sources)
    (selected_eq : QuadrantReadback vertices sources selected)
    (maps_eq : ParameterReadback vertices sources selected maps)
    (sourceOccurrence : Occurrence vertices sources) (targetOccurrence : Occurrence preimages targets)
    (targetOccurrence_eq : targetOccurrence = mapOccurrence map.matrix positive vertices preimages original
      sources targets selected maps selected_eq maps_eq sourceOccurrence) :
    let sourceCell := cellAt (sources.get sourceOccurrence.1) sourceOccurrence.2
    let targetCell := cellAt (targets.get targetOccurrence.1) targetOccurrence.2
    let matrix := (maps.get sourceOccurrence.1) sourceOccurrence.2
    let targetSide := (selected.get sourceOccurrence.1) sourceOccurrence.2
    ∀ (source canonical : RationalCurve)
      (_source_eq : source = segment (vertices sourceOccurrence.1) (vertices (Quadrant.next sourceOccurrence.1)))
      (_canonical_eq : canonical = diamondSide targetOccurrence.1)
      (normalized : Matrix2 Rational) (minimum : Rational)
      (_normalized_eq : normalized = Parameter.normalize matrix sourceCell.lower sourceCell.upper)
      (_minimum_eq : minimum = floor targetSide (vertices sourceOccurrence.1)
        (vertices (Quadrant.next sourceOccurrence.1)) sourceCell)
      (originalPrepared : Prepared source sourceCell.lower sourceCell.upper)
      (_projectedPrepared : Prepared (project source matrix) sourceCell.lower sourceCell.upper)
      (canonicalPrepared : Prepared canonical targetCell.lower targetCell.upper)
      (parameter : Rational) (_parameterPositive : 0 < parameter)
      (sourceProgram canonicalProgram : RefinementProgram)
      (_sourceAdmitted : sourceProgram.Admits (originalPrepared.turningCoefficient parameter))
      (_canonicalAdmitted : canonicalProgram.Admits (canonicalPrepared.turningCoefficient parameter)),
      NamedEquivalent sourceProgram.output.name canonicalProgram.output.name := by
  intro sourceCell targetCell matrix targetSide source canonical source_eq canonical_eq
    normalized minimum normalized_eq minimum_eq
    originalPrepared projectedPrepared canonicalPrepared parameter parameterPositive sourceProgram canonicalProgram
    sourceAdmitted canonicalAdmitted
  have oriented : 0 < (vertices sourceOccurrence.1).re * (vertices (Quadrant.next sourceOccurrence.1)).im -
      (vertices sourceOccurrence.1).im * (vertices (Quadrant.next sourceOccurrence.1)).re := by
    rewrite [original sourceOccurrence.1, original (Quadrant.next sourceOccurrence.1), imageVertices_determinant]
    exact positive
  have selectedOriginal := selected_eq sourceOccurrence
  have matrixOriginal := maps_eq sourceOccurrence
  dsimp only [targetSide] at minimum_eq
  rewrite [selectedOriginal] at matrixOriginal minimum_eq
  have endpoints := imageOccurrence_endpoints map inverse inverse_eq positive vertices preimages original
    inverseOriginal sources targets sourceOccurrence ((selected.get sourceOccurrence.1) sourceOccurrence.2)
    (selected_eq sourceOccurrence) ((maps.get sourceOccurrence.1) sourceOccurrence.2) (maps_eq sourceOccurrence)
  have first := (congrArg (fun occurrence : Occurrence preimages targets =>
    (cellAt (targets.get occurrence.1) occurrence.2).lower) targetOccurrence_eq).trans endpoints.1
  have last := (congrArg (fun occurrence : Occurrence preimages targets =>
    (cellAt (targets.get occurrence.1) occurrence.2).upper) targetOccurrence_eq).trans endpoints.2
  have sideOriginal : targetOccurrence.1 = (selected.get sourceOccurrence.1) sourceOccurrence.2 :=
    congrArg Sigma.fst targetOccurrence_eq
  have canonicalOriginal : canonical = diamondSide
      (quadrant (vertices sourceOccurrence.1) (vertices (Quadrant.next sourceOccurrence.1))
        (cellAt (sources.get sourceOccurrence.1) sourceOccurrence.2)) := by
    exact canonical_eq.trans (congrArg diamondSide (sideOriginal.trans selectedOriginal))
  exact (normalized_output_equivalent (vertices sourceOccurrence.1) (vertices (Quadrant.next sourceOccurrence.1))
    (sources.get sourceOccurrence.1) oriented (cellAt_mem (sources.get sourceOccurrence.1) sourceOccurrence.2)
    source canonical ((maps.get sourceOccurrence.1) sourceOccurrence.2) normalized minimum source_eq matrixOriginal
    normalized_eq minimum_eq canonicalOriginal originalPrepared projectedPrepared canonicalPrepared
    first.symm last.symm parameter parameterPositive canonicalProgram sourceProgram
    canonicalAdmitted sourceAdmitted).symm

/-- Materialize the actual four admitted source-to-paired-canonical row comparisons once.

The retained occurrence map reads the actual original geometric selector.
Each callback receives the original stored program heads, while the
normalized matrices and floor rows are retained outside that callback.
Genuine whole-cell admissions and derived paired endpoints pay every
comparison. Supplied words keep their original ordered cache identities.
-/
def paired_rows (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ side, vertices side = imageVertices map.matrix side)
    (inverseOriginal : ∀ side, preimages side = imageVertices inverse.matrix side)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages)
    (selected : QuadrantBank vertices sources) (maps : ParameterBank vertices sources)
    (selected_eq : QuadrantReadback vertices sources selected)
    (maps_eq : ParameterReadback vertices sources selected maps)
    (forward : Occurrence vertices sources → Occurrence preimages targets)
    (forward_eq : ∀ source, forward source = mapOccurrence map.matrix positive vertices preimages original
      sources targets selected maps selected_eq maps_eq source)
    (curves canonicalCurves : VectorData RationalCurve 4)
    (curves_eq : ∀ side, curves side = segment (vertices side) (vertices (Quadrant.next side)))
    (canonicalCurves_eq : ∀ side, canonicalCurves side = diamondSide side)
    (sourcePreparations : PreparationBank vertices sources curves)
    (projectedPreparations : ProjectedPreparationBank vertices sources curves maps)
    (canonicalPreparations : PreparationBank preimages targets canonicalCurves)
    (normalized : ParameterBank vertices sources) (minima : FloorBank vertices sources)
    (normalized_eq : ∀ source : Occurrence vertices sources,
      (normalized.get source.1) source.2 = Parameter.normalize ((maps.get source.1) source.2)
        (cellAt (sources.get source.1) source.2).lower (cellAt (sources.get source.1) source.2).upper)
    (minima_eq : ∀ source : Occurrence vertices sources,
      (minima.get source.1) source.2 = floor ((selected.get source.1) source.2)
        (vertices source.1) (vertices (Quadrant.next source.1)) (cellAt (sources.get source.1) source.2))
    (sourcePrograms : ProgramBank vertices sources) (canonicalPrograms : ProgramBank preimages targets)
    (parameter : Rational) (parameterPositive : 0 < parameter)
    (sourceAdmitted : ∀ source : Occurrence vertices sources, ((sourcePrograms.get source.1) source.2).Admits
      (((sourcePreparations.get source.1).get source.2).turningCoefficient parameter))
    (canonicalAdmitted : ∀ target : Occurrence preimages targets, ((canonicalPrograms.get target.1) target.2).Admits
      (((canonicalPreparations.get target.1).get target.2).turningCoefficient parameter))
    (sourceWords pairedWords : VectorData (List RefinementProgram) 4)
    (sourceWords_eq : ∀ side, sourceWords side = List.ofFn (fun position => (sourcePrograms.get side) position))
    (pairedWords_eq : ∀ side, pairedWords side = List.ofFn (fun position : Fin (sources.get side).count =>
      let target := forward ⟨side, position⟩
      (canonicalPrograms.get target.1) target.2)) :
    DependentVector (fun side : Quadrant =>
      RefinementProgram.OutputSumComparison (sourceWords side) (pairedWords side)) :=
  DependentVector.ofFn fun side =>
    let sourceRow := sourcePrograms.get side
    let normalizedRow := normalized.get side
    let minimumRow := minima.get side
    let targetAt := fun target : Occurrence preimages targets => (canonicalPrograms.get target.1) target.2
    let retained := RefinementProgram.outputSum_map_compare
      (fun position => sourceRow position) (fun position => targetAt (forward ⟨side, position⟩))
      (fun position first last first_eq last_eq =>
        have firstAdmitted : first.Admits
            (((sourcePreparations.get side).get position).turningCoefficient parameter) :=
          first_eq.symm ▸ sourceAdmitted ⟨side, position⟩
        let target := forward ⟨side, position⟩
        have lastAdmitted : last.Admits
            (((canonicalPreparations.get target.1).get target.2).turningCoefficient parameter) :=
          last_eq.symm ▸ canonicalAdmitted target
        paired_output_equivalent map inverse inverse_eq positive vertices preimages original inverseOriginal
          sources targets selected maps selected_eq maps_eq ⟨side, position⟩ target (forward_eq ⟨side, position⟩)
          (curves side) (canonicalCurves target.1) (curves_eq side) (canonicalCurves_eq target.1)
          (normalizedRow position) (minimumRow position) (normalized_eq ⟨side, position⟩) (minima_eq ⟨side, position⟩)
          ((sourcePreparations.get side).get position) ((projectedPreparations.get side).get position)
          ((canonicalPreparations.get target.1).get target.2) parameter parameterPositive first last
          firstAdmitted lastAdmitted)
      (List.ofFn fun position : Fin (sources.get side).count => position)
    have firstWord :
        (List.ofFn (fun position : Fin (sources.get side).count => position)).map
          (fun position => sourceRow position) = sourceWords side :=
      map_ofFn.trans (sourceWords_eq side).symm
    have lastWord :
        (List.ofFn (fun position : Fin (sources.get side).count => position)).map
          (fun position => targetAt (forward ⟨side, position⟩)) = pairedWords side :=
      map_ofFn.trans (pairedWords_eq side).symm
    RefinementProgram.OutputSumComparison.ofOutputs retained.first retained.last
      (retained.source_eq.trans (congrArg RefinementProgram.outputSum firstWord))
      (retained.target_eq.trans (congrArg RefinementProgram.outputSum lastWord)) retained.equivalent

/-- Derive all four original whole-to-piece partition rows while adopting their supplied original output folds.

Each whole preparation and its same-parent supplied piece preparations
provide the true affine coefficient chain. Actual independent admissions
and the original consecutive-cell walk derive reassembly. No supplied
output comparison, turn or period equality is required.
-/
def partition_rows (vertices : VectorData Canonical 4) (actual : PartitionBank vertices)
    (curves : VectorData RationalCurve 4)
    (wholePreparations : DependentVector (fun side : Quadrant => Prepared (curves side) 0 1))
    (pieces : PreparationBank vertices actual curves)
    (wholePrograms : VectorData RefinementProgram 4) (programs : ProgramBank vertices actual)
    (parameter : Rational)
    (wholeAdmitted : ∀ side, (wholePrograms side).Admits ((wholePreparations.get side).turningCoefficient parameter))
    (admitted : ∀ source : Occurrence vertices actual, ((programs.get source.1) source.2).Admits
      (((pieces.get source.1).get source.2).turningCoefficient parameter))
    (wholeWords pieceWords : VectorData (List RefinementProgram) 4)
    (wholeWords_eq : ∀ side, wholeWords side = [wholePrograms side])
    (pieceWords_eq : ∀ side, pieceWords side = List.ofFn (fun position => (programs.get side) position))
    (wholeFolds pieceFolds : VectorData CoherentNamed 4)
    (wholeFolds_eq : ∀ side, wholeFolds side = RefinementProgram.outputSum (wholeWords side))
    (pieceFolds_eq : ∀ side, pieceFolds side = RefinementProgram.outputSum (pieceWords side)) :
    DependentVector (fun side : Quadrant =>
      RefinementProgram.OutputSumComparison (wholeWords side) (pieceWords side)) :=
  DependentVector.ofFn fun side =>
    let retained := (wholePreparations.get side).partition_compare parameter (actual.get side)
      (fun position => cellAt (actual.get side) position) (fun _ => rfl) (pieces.get side)
      (wholePrograms side) (wholeAdmitted side) (fun position => (programs.get side) position)
      (fun position => admitted ⟨side, position⟩) (pieceWords side) (pieceWords_eq side)
      (wholeFolds side) (pieceFolds side)
      ((wholeFolds_eq side).trans (congrArg RefinementProgram.outputSum (wholeWords_eq side)))
      (pieceFolds_eq side)
    RefinementProgram.OutputSumComparison.ofOutputs retained.first retained.last
      (retained.source_eq.trans (congrArg RefinementProgram.outputSum (wholeWords_eq side).symm))
      retained.target_eq retained.equivalent

/-- Reassemble the full admitted original matrix-image loop against its same-parameter four-side diamond source bank.

Both original partition banks and the actual exhaustive geometric
bijection determine every source/canonical occurrence. Genuine whole and
piece admissions construct all radial and partition comparisons. Supplied
whole-row, canonical-piece and geometric folds remain the same caches;
the comparison derives the period reading without a winding or desired
integral balance premise. Its units retain the supplied positive parameter.
-/
def full_period_compare (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ side, vertices side = imageVertices map.matrix side)
    (inverseOriginal : ∀ side, preimages side = imageVertices inverse.matrix side)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages)
    (selected : QuadrantBank vertices sources) (maps : ParameterBank vertices sources)
    (backSelected : QuadrantBank preimages targets) (backMaps : ParameterBank preimages targets)
    (selected_eq : QuadrantReadback vertices sources selected)
    (maps_eq : ParameterReadback vertices sources selected maps)
    (backSelected_eq : QuadrantReadback preimages targets backSelected)
    (backMaps_eq : ParameterReadback preimages targets backSelected backMaps)
    (bijection : ListBijection (occurrences vertices sources) (occurrences preimages targets))
    (bijection_eq : bijection = pairingOfTables map inverse inverse_eq positive vertices preimages original
      inverseOriginal sources targets selected maps backSelected backMaps
      selected_eq maps_eq backSelected_eq backMaps_eq)
    (curves canonicalCurves : VectorData RationalCurve 4)
    (curves_eq : ∀ side, curves side = segment (vertices side) (vertices (Quadrant.next side)))
    (canonicalCurves_eq : ∀ side, canonicalCurves side = diamondSide side)
    (wholePreparations : DependentVector (fun side : Quadrant => Prepared (curves side) 0 1))
    (wholeCanonicalPreparations : DependentVector (fun side : Quadrant => Prepared (canonicalCurves side) 0 1))
    (sourcePreparations : PreparationBank vertices sources curves)
    (projectedPreparations : ProjectedPreparationBank vertices sources curves maps)
    (canonicalPreparations : PreparationBank preimages targets canonicalCurves)
    (normalized : ParameterBank vertices sources) (minima : FloorBank vertices sources)
    (normalized_eq : ∀ source : Occurrence vertices sources,
      (normalized.get source.1) source.2 = Parameter.normalize ((maps.get source.1) source.2)
        (cellAt (sources.get source.1) source.2).lower (cellAt (sources.get source.1) source.2).upper)
    (minima_eq : ∀ source : Occurrence vertices sources,
      (minima.get source.1) source.2 = floor ((selected.get source.1) source.2)
        (vertices source.1) (vertices (Quadrant.next source.1)) (cellAt (sources.get source.1) source.2))
    (wholePrograms wholeCanonicalPrograms : VectorData RefinementProgram 4)
    (sourcePrograms : ProgramBank vertices sources) (canonicalPrograms : ProgramBank preimages targets)
    (parameter : Rational) (parameterPositive : 0 < parameter)
    (wholeAdmitted : ∀ side, (wholePrograms side).Admits ((wholePreparations.get side).turningCoefficient parameter))
    (wholeCanonicalAdmitted : ∀ side, (wholeCanonicalPrograms side).Admits
      ((wholeCanonicalPreparations.get side).turningCoefficient parameter))
    (sourceAdmitted : ∀ source : Occurrence vertices sources, ((sourcePrograms.get source.1) source.2).Admits
      (((sourcePreparations.get source.1).get source.2).turningCoefficient parameter))
    (canonicalAdmitted : ∀ target : Occurrence preimages targets, ((canonicalPrograms.get target.1) target.2).Admits
      (((canonicalPreparations.get target.1).get target.2).turningCoefficient parameter))
    (wholeWords wholeCanonicalWords sourceWords pairedWords canonicalWords : VectorData (List RefinementProgram) 4)
    (wholeWords_eq : ∀ side, wholeWords side = [wholePrograms side])
    (wholeCanonicalWords_eq : ∀ side, wholeCanonicalWords side = [wholeCanonicalPrograms side])
    (sourceWords_eq : ∀ side, sourceWords side = List.ofFn (fun position => (sourcePrograms.get side) position))
    (pairedWords_eq : ∀ side, pairedWords side = List.ofFn (fun position : Fin (sources.get side).count =>
      let target := bijection.forward ⟨side, position⟩
      (canonicalPrograms.get target.1) target.2))
    (canonicalWords_eq : ∀ side, canonicalWords side =
      List.ofFn (fun position => (canonicalPrograms.get side) position))
    (wholeFolds wholeCanonicalFolds canonicalPieceFolds : VectorData CoherentNamed 4)
    (wholeFolds_eq : ∀ side, wholeFolds side = RefinementProgram.outputSum (wholeWords side))
    (wholeCanonicalFolds_eq : ∀ side, wholeCanonicalFolds side = RefinementProgram.outputSum (wholeCanonicalWords side))
    (canonicalPieceFolds_eq : ∀ side, canonicalPieceFolds side = RefinementProgram.outputSum (canonicalWords side))
    (pairedGeometric canonicalGeometric : GeometricApproximation)
    (pairedGeometric_eq : pairedGeometric = RefinementProgram.geometricSum
      ((List.ofFn (fun side : Quadrant => side)).flatMap (fun side => pairedWords side)))
    (canonicalGeometric_eq : canonicalGeometric = RefinementProgram.geometricSum
      ((List.ofFn (fun side : Quadrant => side)).flatMap (fun side => canonicalWords side))) :
    RefinementProgram.OutputSumComparison
      ((List.ofFn (fun side : Quadrant => side)).flatMap (fun side => wholeWords side))
      ((List.ofFn (fun side : Quadrant => side)).flatMap (fun side => wholeCanonicalWords side)) :=
  let sides := List.ofFn fun side : Quadrant => side
  have forward_eq (source : Occurrence vertices sources) :
      bijection.forward source = mapOccurrence map.matrix positive vertices preimages original
        sources targets selected maps selected_eq maps_eq source :=
    (congrArg (fun retained : ListBijection (occurrences vertices sources) (occurrences preimages targets) =>
      retained.forward source) bijection_eq).trans
        (pairingOfTables_forward map inverse inverse_eq positive vertices preimages original inverseOriginal
          sources targets selected maps backSelected backMaps selected_eq maps_eq backSelected_eq backMaps_eq source)
  let radial := paired_rows map inverse inverse_eq positive vertices preimages original inverseOriginal sources targets
    selected maps selected_eq maps_eq bijection.forward forward_eq curves canonicalCurves curves_eq canonicalCurves_eq
    sourcePreparations projectedPreparations canonicalPreparations normalized minima normalized_eq minima_eq
    sourcePrograms canonicalPrograms parameter parameterPositive sourceAdmitted canonicalAdmitted
    sourceWords pairedWords sourceWords_eq pairedWords_eq
  let sourcePieceFolds := vectorOfFn fun side : Quadrant => (radial.get side).first
  have sourcePieceFolds_eq (side : Quadrant) :
      sourcePieceFolds side = RefinementProgram.outputSum (sourceWords side) :=
    (vectorOfFn_apply _ side).trans (radial.get side).source_eq
  let sourceRows := partition_rows vertices sources curves wholePreparations sourcePreparations
    wholePrograms sourcePrograms parameter wholeAdmitted sourceAdmitted wholeWords sourceWords
    wholeWords_eq sourceWords_eq wholeFolds sourcePieceFolds wholeFolds_eq sourcePieceFolds_eq
  let combinedRows := DependentVector.ofFn fun side : Quadrant =>
    let source := sourceRows.get side
    let paired := radial.get side
    have same : source.last = paired.first := source.target_eq.trans paired.source_eq.symm
    let aligned := Eq.ndrec (motive := fun name => NamedEquivalent source.last.name name)
      (NamedEquivalent.refl source.last.name) (congrArg (fun output : CoherentNamed => output.name) same)
    RefinementProgram.OutputSumComparison.ofOutputs source.first paired.last source.source_eq paired.target_eq
      (source.equivalent.trans (aligned.trans paired.equivalent))
  let source := RefinementProgram.OutputSumComparison.flatMap wholeWords pairedWords combinedRows sides
  let canonicalRows := partition_rows preimages targets canonicalCurves wholeCanonicalPreparations canonicalPreparations
    wholeCanonicalPrograms canonicalPrograms parameter wholeCanonicalAdmitted canonicalAdmitted
    wholeCanonicalWords canonicalWords wholeCanonicalWords_eq canonicalWords_eq
    wholeCanonicalFolds canonicalPieceFolds wholeCanonicalFolds_eq canonicalPieceFolds_eq
  let canonical := RefinementProgram.OutputSumComparison.flatMap wholeCanonicalWords canonicalWords canonicalRows sides
  let canonicalAt := fun target : Occurrence preimages targets => (canonicalPrograms.get target.1) target.2
  have sourceOrder := occurrences_map vertices sources (fun source => canonicalAt (bijection.forward source))
    pairedWords pairedWords_eq
  have targetOrder := occurrences_map preimages targets canonicalAt canonicalWords canonicalWords_eq
  have order : List.Perm (sides.flatMap (fun side => pairedWords side))
      (sides.flatMap (fun side => canonicalWords side)) := by
    have retained := Permutation.map canonicalAt
      (bijection.map_forward_perm (occurrences_nodup vertices sources) (occurrences_nodup preimages targets))
    rewrite [Map.map_map] at retained
    change List.Perm ((occurrences vertices sources).map (fun source => canonicalAt (bijection.forward source)))
      ((occurrences preimages targets).map canonicalAt) at retained
    rewrite [sourceOrder, targetOrder] at retained
    exact retained
  let reordered := RefinementProgram.outputSum_reordering_ofOutputs order source.last canonical.last
    pairedGeometric canonicalGeometric source.target_eq canonical.target_eq pairedGeometric_eq canonicalGeometric_eq
  RefinementProgram.OutputSumComparison.ofOutputs source.first canonical.first source.source_eq canonical.source_eq
    (source.equivalent.trans (reordered.trans canonical.equivalent.symm))

open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Integration.Program

/-- The paired-cell scale is nonnegative under the original denominator and program error bounds. -/
private theorem pairedScale_nonneg
    (determinant minimum canonicalError sourceError : Rational)
    (positive : 0 < minimum) (canonicalNonneg : 0 ≤ canonicalError) (sourceNonneg : 0 ≤ sourceError) :
    0 ≤ 4 * ((determinant ^ 2 / minimum ^ 4) * canonicalError + sourceError) := by
  have derivativeNonneg := Field.div_nonneg_direct (Arithmetic.sq_nonneg_direct determinant)
    (Arithmetic.pow_pos_direct positive 4).le
  have scaleNonneg := Arithmetic.mul_nonneg_direct derivativeNonneg canonicalNonneg
  exact Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
    (Arithmetic.add_le_add_direct scaleNonneg sourceNonneg)

/-- Actual paired-cell geometry and admissions derive the retained normalized finite-sample payment.

Both original programmes, supplied preparations, actual mapped endpoints,
normalized homography and positive denominator floor remain the same
operands. No output or geometric observation is constructed by this law.
-/
theorem paired_sample_bounds (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ side, vertices side = imageVertices map.matrix side)
    (inverseOriginal : ∀ side, preimages side = imageVertices inverse.matrix side)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages)
    (selected : QuadrantBank vertices sources) (maps : ParameterBank vertices sources)
    (selected_eq : QuadrantReadback vertices sources selected)
    (maps_eq : ParameterReadback vertices sources selected maps)
    (sourceOccurrence : Occurrence vertices sources) (targetOccurrence : Occurrence preimages targets)
    (targetOccurrence_eq : targetOccurrence = mapOccurrence map.matrix positive vertices preimages original
      sources targets selected maps selected_eq maps_eq sourceOccurrence) :
    let sourceCell := cellAt (sources.get sourceOccurrence.1) sourceOccurrence.2
    let targetCell := cellAt (targets.get targetOccurrence.1) targetOccurrence.2
    let matrix := (maps.get sourceOccurrence.1) sourceOccurrence.2
    let targetSide := (selected.get sourceOccurrence.1) sourceOccurrence.2
    ∀ (source canonical : RationalCurve)
      (_source_eq : source = segment (vertices sourceOccurrence.1) (vertices (Quadrant.next sourceOccurrence.1)))
      (_canonical_eq : canonical = diamondSide targetOccurrence.1)
      (normalized : Matrix2 Rational) (minimum : Rational)
      (_normalized_eq : normalized = Parameter.normalize matrix sourceCell.lower sourceCell.upper)
      (_minimum_eq : minimum = floor targetSide (vertices sourceOccurrence.1)
        (vertices (Quadrant.next sourceOccurrence.1)) sourceCell)
      (originalPrepared : Prepared source sourceCell.lower sourceCell.upper)
      (_projectedPrepared : Prepared (project source matrix) sourceCell.lower sourceCell.upper)
      (canonicalPrepared : Prepared canonical targetCell.lower targetCell.upper)
      (parameter : Rational) (_parameterPositive : 0 < parameter)
      (sourceProgram canonicalProgram : RefinementProgram)
      (_sourceAdmitted : sourceProgram.Admits (originalPrepared.turningCoefficient parameter))
      (_canonicalAdmitted : canonicalProgram.Admits (canonicalPrepared.turningCoefficient parameter)),
      let payment := 4 * ((normalized.determinant ^ 2 / minimum ^ 4) * canonicalProgram.errorScale +
        sourceProgram.errorScale)
      0 ≤ payment ∧ ∀ stage, normSq
        ((canonicalProgram.model stage).integralSample - (sourceProgram.model stage).integralSample) ≤
          quarterRadius payment stage := by
  intro sourceCell targetCell matrix targetSide source canonical source_eq canonical_eq
    normalized minimum normalized_eq minimum_eq
    originalPrepared projectedPrepared canonicalPrepared parameter parameterPositive sourceProgram canonicalProgram
    sourceAdmitted canonicalAdmitted
  have oriented : 0 < (vertices sourceOccurrence.1).re * (vertices (Quadrant.next sourceOccurrence.1)).im -
      (vertices sourceOccurrence.1).im * (vertices (Quadrant.next sourceOccurrence.1)).re := by
    rewrite [original sourceOccurrence.1, original (Quadrant.next sourceOccurrence.1), imageVertices_determinant]
    exact positive
  have selectedOriginal := selected_eq sourceOccurrence
  have matrixOriginal := maps_eq sourceOccurrence
  dsimp only [targetSide] at minimum_eq
  rewrite [selectedOriginal] at matrixOriginal minimum_eq
  have endpoints := imageOccurrence_endpoints map inverse inverse_eq positive vertices preimages original
    inverseOriginal sources targets sourceOccurrence ((selected.get sourceOccurrence.1) sourceOccurrence.2)
    (selected_eq sourceOccurrence) ((maps.get sourceOccurrence.1) sourceOccurrence.2) (maps_eq sourceOccurrence)
  have first := (congrArg (fun occurrence : Occurrence preimages targets =>
    (cellAt (targets.get occurrence.1) occurrence.2).lower) targetOccurrence_eq).trans endpoints.1
  have last := (congrArg (fun occurrence : Occurrence preimages targets =>
    (cellAt (targets.get occurrence.1) occurrence.2).upper) targetOccurrence_eq).trans endpoints.2
  have sideOriginal : targetOccurrence.1 = (selected.get sourceOccurrence.1) sourceOccurrence.2 :=
    congrArg Sigma.fst targetOccurrence_eq
  have canonicalOriginal : canonical = diamondSide
      (quadrant (vertices sourceOccurrence.1) (vertices (Quadrant.next sourceOccurrence.1))
        (cellAt (sources.get sourceOccurrence.1) sourceOccurrence.2)) := by
    exact canonical_eq.trans (congrArg diamondSide (sideOriginal.trans selectedOriginal))
  have minimumPositive : 0 < minimum := minimum_eq.symm ▸
    floor_positive (vertices sourceOccurrence.1) (vertices (Quadrant.next sourceOccurrence.1))
      (sources.get sourceOccurrence.1) oriented.ne' (cellAt_mem (sources.get sourceOccurrence.1) sourceOccurrence.2)
  refine ⟨pairedScale_nonneg normalized.determinant minimum canonicalProgram.errorScale sourceProgram.errorScale
    minimumPositive canonicalProgram.errorScale_nonneg sourceProgram.errorScale_nonneg, ?_⟩
  intro stage
  exact normalized_sample_le (vertices sourceOccurrence.1) (vertices (Quadrant.next sourceOccurrence.1))
    (sources.get sourceOccurrence.1) oriented (cellAt_mem (sources.get sourceOccurrence.1) sourceOccurrence.2)
    source canonical ((maps.get sourceOccurrence.1) sourceOccurrence.2) normalized minimum source_eq matrixOriginal
    normalized_eq minimum_eq canonicalOriginal originalPrepared projectedPrepared canonicalPrepared
    first.symm last.symm parameter parameterPositive canonicalProgram sourceProgram
    canonicalAdmitted sourceAdmitted stage

/-- Compare the two supplied original observations through their genuine paired-cell sample payment.

The two saved output-to-geometric controllers are used verbatim. Only the
missing comparison between their actual geometric samples is constructed;
neither programme, head, geometric stream nor prior controller is replayed.
-/
def paired_output_equivalent_ofObservations (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ side, vertices side = imageVertices map.matrix side)
    (inverseOriginal : ∀ side, preimages side = imageVertices inverse.matrix side)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages)
    (selected : QuadrantBank vertices sources) (maps : ParameterBank vertices sources)
    (selected_eq : QuadrantReadback vertices sources selected)
    (maps_eq : ParameterReadback vertices sources selected maps)
    (sourceOccurrence : Occurrence vertices sources) (targetOccurrence : Occurrence preimages targets)
    (targetOccurrence_eq : targetOccurrence = mapOccurrence map.matrix positive vertices preimages original
      sources targets selected maps selected_eq maps_eq sourceOccurrence) :
    let sourceCell := cellAt (sources.get sourceOccurrence.1) sourceOccurrence.2
    let targetCell := cellAt (targets.get targetOccurrence.1) targetOccurrence.2
    let matrix := (maps.get sourceOccurrence.1) sourceOccurrence.2
    let targetSide := (selected.get sourceOccurrence.1) sourceOccurrence.2
    ∀ (source canonical : RationalCurve)
      (_source_eq : source = segment (vertices sourceOccurrence.1) (vertices (Quadrant.next sourceOccurrence.1)))
      (_canonical_eq : canonical = diamondSide targetOccurrence.1)
      (normalized : Matrix2 Rational) (minimum : Rational)
      (_normalized_eq : normalized = Parameter.normalize matrix sourceCell.lower sourceCell.upper)
      (_minimum_eq : minimum = floor targetSide (vertices sourceOccurrence.1)
        (vertices (Quadrant.next sourceOccurrence.1)) sourceCell)
      (originalPrepared : Prepared source sourceCell.lower sourceCell.upper)
      (_projectedPrepared : Prepared (project source matrix) sourceCell.lower sourceCell.upper)
      (canonicalPrepared : Prepared canonical targetCell.lower targetCell.upper)
      (parameter : Rational) (_parameterPositive : 0 < parameter)
      (sourceProgram canonicalProgram : RefinementProgram)
      (_sourceAdmitted : sourceProgram.Admits (originalPrepared.turningCoefficient parameter))
      (_canonicalAdmitted : canonicalProgram.Admits (canonicalPrepared.turningCoefficient parameter)),
      ∀ (sourceObservation : sourceProgram.Observation) (canonicalObservation : canonicalProgram.Observation),
        NamedEquivalent sourceObservation.output.name canonicalObservation.output.name := by
  intro sourceCell targetCell matrix targetSide source canonical source_eq canonical_eq
    normalized minimum normalized_eq minimum_eq originalPrepared projectedPrepared canonicalPrepared
    parameter parameterPositive sourceProgram canonicalProgram sourceAdmitted canonicalAdmitted
    sourceObservation canonicalObservation
  have bounds := paired_sample_bounds map inverse inverse_eq positive vertices preimages original inverseOriginal
    sources targets selected maps selected_eq maps_eq sourceOccurrence targetOccurrence targetOccurrence_eq
    source canonical source_eq canonical_eq normalized minimum normalized_eq minimum_eq
    originalPrepared projectedPrepared canonicalPrepared parameter parameterPositive sourceProgram canonicalProgram
    sourceAdmitted canonicalAdmitted
  let compared := Comparison.geometricNamed_equivalent_of_samples_close
    canonicalObservation.geometric sourceObservation.geometric
    (4 * ((normalized.determinant ^ 2 / minimum ^ 4) * canonicalProgram.errorScale + sourceProgram.errorScale))
    bounds.1 (by
      intro stage
      rewrite [canonicalObservation.geometric_original, sourceObservation.geometric_original]
      exact bounds.2 stage)
  exact (canonicalObservation.comparison.trans (compared.trans sourceObservation.comparison.symm)).symm

/-- The supplied bank retains each original programme head, geometric view and completed controller. -/
abbrev ObservationBank (vertices : VectorData Canonical 4) (actual : PartitionBank vertices)
    (programs : ProgramBank vertices actual) :=
  DependentVector (fun side : Quadrant => DependentVector (fun entry : Fin (actual.get side).count =>
    ((programs.get side) entry).Observation))

open Purelib.Approximation.Gaussian.Coherent.Additive

/-- Derive every actual paired row while preserving the supplied original observations and whole row folds.

Only the missing sample comparisons and proper-tail additions are built.
The stored source/target heads, geometric streams and completed controllers
are read from the same supplied observation banks at their actual paired
occurrences; neither programme output nor comparison factories are replayed.
-/
def paired_rows_ofObservations (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ side, vertices side = imageVertices map.matrix side)
    (inverseOriginal : ∀ side, preimages side = imageVertices inverse.matrix side)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages)
    (selected : QuadrantBank vertices sources) (maps : ParameterBank vertices sources)
    (selected_eq : QuadrantReadback vertices sources selected)
    (maps_eq : ParameterReadback vertices sources selected maps)
    (forward : Occurrence vertices sources → Occurrence preimages targets)
    (forward_eq : ∀ source, forward source = mapOccurrence map.matrix positive vertices preimages original
      sources targets selected maps selected_eq maps_eq source)
    (curves canonicalCurves : VectorData RationalCurve 4)
    (curves_eq : ∀ side, curves side = segment (vertices side) (vertices (Quadrant.next side)))
    (canonicalCurves_eq : ∀ side, canonicalCurves side = diamondSide side)
    (sourcePreparations : PreparationBank vertices sources curves)
    (projectedPreparations : ProjectedPreparationBank vertices sources curves maps)
    (canonicalPreparations : PreparationBank preimages targets canonicalCurves)
    (normalized : ParameterBank vertices sources) (minima : FloorBank vertices sources)
    (normalized_eq : ∀ source : Occurrence vertices sources,
      (normalized.get source.1) source.2 = Parameter.normalize ((maps.get source.1) source.2)
        (cellAt (sources.get source.1) source.2).lower (cellAt (sources.get source.1) source.2).upper)
    (minima_eq : ∀ source : Occurrence vertices sources,
      (minima.get source.1) source.2 = floor ((selected.get source.1) source.2)
        (vertices source.1) (vertices (Quadrant.next source.1)) (cellAt (sources.get source.1) source.2))
    (sourcePrograms : ProgramBank vertices sources) (canonicalPrograms : ProgramBank preimages targets)
    (parameter : Rational) (parameterPositive : 0 < parameter)
    (sourceAdmitted : ∀ source : Occurrence vertices sources, ((sourcePrograms.get source.1) source.2).Admits
      (((sourcePreparations.get source.1).get source.2).turningCoefficient parameter))
    (canonicalAdmitted : ∀ target : Occurrence preimages targets, ((canonicalPrograms.get target.1) target.2).Admits
      (((canonicalPreparations.get target.1).get target.2).turningCoefficient parameter))
    (sourceObservations : ObservationBank vertices sources sourcePrograms)
    (canonicalObservations : ObservationBank preimages targets canonicalPrograms)
    (sourceFolds pairedFolds : VectorData CoherentNamed 4)
    (sourceFoldsOriginal : ∀ side, sourceFolds side = Sum.sumList
      (List.ofFn fun entry => ((sourceObservations.get side).get entry).output))
    (pairedFoldsOriginal : ∀ side, pairedFolds side = Sum.sumList
      (List.ofFn fun entry : Fin (sources.get side).count =>
        let target := forward ⟨side, entry⟩
        ((canonicalObservations.get target.1).get target.2).output)) :
    DependentVector (fun side : Quadrant => RefinementProgram.OutputSumComparison
      (List.ofFn fun entry => (sourcePrograms.get side) entry)
      (List.ofFn fun entry : Fin (sources.get side).count =>
        let target := forward ⟨side, entry⟩
        (canonicalPrograms.get target.1) target.2)) :=
  DependentVector.ofFn fun side =>
    let sourceAt := fun entry : Fin (sources.get side).count => (sourcePrograms.get side) entry
    let targetAt := fun entry : Fin (sources.get side).count =>
      let target := forward ⟨side, entry⟩
      (canonicalPrograms.get target.1) target.2
    let before := fun entry : Fin (sources.get side).count => (sourceObservations.get side).get entry
    let after := fun entry : Fin (sources.get side).count =>
      let target := forward ⟨side, entry⟩
      (canonicalObservations.get target.1).get target.2
    let positions := List.ofFn fun entry : Fin (sources.get side).count => entry
    have firstWord : positions.map sourceAt = List.ofFn sourceAt := map_ofFn
    have lastWord : positions.map targetAt = List.ofFn targetAt := map_ofFn
    have firstOriginal : sourceFolds side = RefinementProgram.outputSum (positions.map sourceAt) :=
      (sourceFoldsOriginal side).trans
        ((RefinementProgram.outputSum_ofFn_heads sourceAt (fun entry => (before entry).output)
          (fun entry => (before entry).output_original)).trans
          (congrArg RefinementProgram.outputSum firstWord.symm))
    have lastOriginal : pairedFolds side = RefinementProgram.outputSum (positions.map targetAt) :=
      (pairedFoldsOriginal side).trans
        ((RefinementProgram.outputSum_ofFn_heads targetAt (fun entry => (after entry).output)
          (fun entry => (after entry).output_original)).trans
          (congrArg RefinementProgram.outputSum lastWord.symm))
    let retained := RefinementProgram.outputSum_map_compare_ofObservations sourceAt targetAt
      (fun entry => (before entry).output) (fun entry => (after entry).output)
      (fun entry => (before entry).output_original) (fun entry => (after entry).output_original)
      (fun entry =>
        let target := forward ⟨side, entry⟩
        paired_output_equivalent_ofObservations map inverse inverse_eq positive vertices preimages
          original inverseOriginal sources targets selected maps selected_eq maps_eq
          ⟨side, entry⟩ target (forward_eq ⟨side, entry⟩)
          (curves side) (canonicalCurves target.1) (curves_eq side) (canonicalCurves_eq target.1)
          ((normalized.get side) entry) ((minima.get side) entry)
          (normalized_eq ⟨side, entry⟩) (minima_eq ⟨side, entry⟩)
          ((sourcePreparations.get side).get entry) ((projectedPreparations.get side).get entry)
          ((canonicalPreparations.get target.1).get target.2) parameter parameterPositive
          (sourceAt entry) (targetAt entry) (sourceAdmitted ⟨side, entry⟩) (canonicalAdmitted target)
          (before entry) (after entry)) positions (sourceFolds side) (pairedFolds side)
      firstOriginal lastOriginal
    RefinementProgram.OutputSumComparison.ofOutputs retained.first retained.last
      (retained.source_eq.trans (congrArg RefinementProgram.outputSum firstWord))
      (retained.target_eq.trans (congrArg RefinementProgram.outputSum lastWord)) retained.equivalent

/-- Actual partition admissions compare each supplied whole observation with its retained ordered cell fold.

The genuine quotient-tangent restriction and original exhaustive partition
walk derive the finite sample payment. Every per-cell and whole original
observation controller is reused. Only the missing folded comparison and
paid whole-to-pieces controller are constructed.
-/
def partition_rows_ofObservations (vertices : VectorData Canonical 4) (actual : PartitionBank vertices)
    (curves : VectorData RationalCurve 4)
    (wholePreparations : DependentVector (fun side : Quadrant => Prepared (curves side) 0 1))
    (pieces : PreparationBank vertices actual curves)
    (wholePrograms : VectorData RefinementProgram 4) (programs : ProgramBank vertices actual)
    (parameter : Rational)
    (wholeAdmitted : ∀ side, (wholePrograms side).Admits ((wholePreparations.get side).turningCoefficient parameter))
    (admitted : ∀ source : Occurrence vertices actual, ((programs.get source.1) source.2).Admits
      (((pieces.get source.1).get source.2).turningCoefficient parameter))
    (wholeObservations : DependentVector (fun side : Quadrant => (wholePrograms side).Observation))
    (observations : ObservationBank vertices actual programs)
    (folds : VectorData CoherentNamed 4) (geometricFolds : VectorData GeometricApproximation 4)
    (foldsOriginal : ∀ side, folds side = Sum.sumList
      (List.ofFn fun entry => ((observations.get side).get entry).output))
    (geometricFoldsOriginal : ∀ side, geometricFolds side = Sum.geometricList
      (List.ofFn fun entry => ((observations.get side).get entry).geometric)) :
    DependentVector (fun side : Quadrant =>
      NamedEquivalent (wholeObservations.get side).output.name (folds side).name) :=
  DependentVector.ofFn fun side =>
    let positions := List.ofFn fun entry : Fin (actual.get side).count => entry
    let programAt := fun entry : Fin (actual.get side).count => (programs.get side) entry
    let observed := fun entry : Fin (actual.get side).count => (observations.get side).get entry
    let whole := wholeObservations.get side
    have headWord : positions.map (fun entry => (observed entry).output) =
        List.ofFn (fun entry => (observed entry).output) := map_ofFn
    have viewWord : positions.map (fun entry => (observed entry).geometric) =
        List.ofFn (fun entry => (observed entry).geometric) := map_ofFn
    have headsOriginal : folds side = Sum.sumList (positions.map fun entry => (observed entry).output) :=
      (foldsOriginal side).trans (congrArg Sum.sumList headWord.symm)
    have viewsOriginal : geometricFolds side = Sum.geometricList
        (positions.map fun entry => (observed entry).geometric) :=
      (geometricFoldsOriginal side).trans (congrArg Sum.geometricList viewWord.symm)
    let folded := Sum.equivalent_geometric_ofHeadComparisons
      (fun entry => (observed entry).output) (fun entry => (observed entry).geometric)
      (fun entry => (observed entry).comparison) positions (folds side) (geometricFolds side)
      headsOriginal viewsOriginal
    RefinementProgram.whole_word_output_equivalent_ofObservations
      (wholePrograms side) programAt positions (List.ofFn programAt) map_ofFn
      (fun entry => (observed entry).output) (fun entry => (observed entry).geometric)
      (fun entry => (observed entry).output_original) (fun entry => (observed entry).geometric_original)
      whole.output (folds side) whole.geometric (geometricFolds side)
      whole.output_original whole.geometric_original headsOriginal viewsOriginal
      (fun entry => (observed entry).comparison) (fun entry => (observed entry).comparison_original)
      whole.comparison whole.comparison_original folded rfl
      (RefinementProgram.Admits.restrictionScale (wholePrograms side).errorScale (List.ofFn programAt))
      (RefinementProgram.Admits.restrictionScale_nonneg _ (wholePrograms side).errorScale_nonneg _)
      (by
        intro stage
        rewrite [← RefinementProgram.geometricSum_sample_eq_gaussianSum]
        exact (wholePreparations.get side).partition_sample_le parameter (actual.get side)
          (fun entry => cellAt (actual.get side) entry) (fun _ => rfl) (pieces.get side)
          (wholePrograms side) (wholeAdmitted side) programAt (fun entry => admitted ⟨side, entry⟩) stage)

namespace ObservationBank

/-- Actual retained cell-head provenance identifies the same original programme fold in its exact occurrence order. -/
theorem output_fold_original {vertices : VectorData Canonical 4} {actual : PartitionBank vertices}
    {programs : ProgramBank vertices actual} (observations : ObservationBank vertices actual programs)
    (word : List (Occurrence vertices actual)) :
    Sum.sumList (word.map fun entry => ((observations.get entry.1).get entry.2).output) =
      RefinementProgram.outputSum (word.map fun entry => (programs.get entry.1) entry.2) := by
  have retained := Map.map_congr_left
    (function := fun entry : Occurrence vertices actual => ((observations.get entry.1).get entry.2).output)
    (other := fun entry : Occurrence vertices actual => ((programs.get entry.1) entry.2).output)
    (values := word) (fun entry _member => ((observations.get entry.1).get entry.2).output_original)
  have composed := Map.map_map RefinementProgram.output
    (fun entry : Occurrence vertices actual => (programs.get entry.1) entry.2) word
  exact (congrArg Sum.sumList (retained.trans composed.symm)).trans
    (RefinementProgram.outputSum_eq_sumList _).symm

end ObservationBank

/-- Reassemble the actual matrix-image period while retaining every supplied observation and whole fold.

The original geometric pairing determines every matched cell. Genuine
normalized sample bounds compare those exact observations, and original
partition sample laws compare the whole and cut sources. The existing
observed row/flattening operations retain all supplied head, geometric and
controller caches. A true occurrence permutation supplies reordering;
no desired output, winding or period balance is an input.
-/
def full_period_compare_ofObservations (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ side, vertices side = imageVertices map.matrix side)
    (inverseOriginal : ∀ side, preimages side = imageVertices inverse.matrix side)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages)
    (selected : QuadrantBank vertices sources) (maps : ParameterBank vertices sources)
    (backSelected : QuadrantBank preimages targets) (backMaps : ParameterBank preimages targets)
    (selected_eq : QuadrantReadback vertices sources selected)
    (maps_eq : ParameterReadback vertices sources selected maps)
    (backSelected_eq : QuadrantReadback preimages targets backSelected)
    (backMaps_eq : ParameterReadback preimages targets backSelected backMaps)
    (bijection : ListBijection (occurrences vertices sources) (occurrences preimages targets))
    (bijection_eq : bijection = pairingOfTables map inverse inverse_eq positive vertices preimages original
      inverseOriginal sources targets selected maps backSelected backMaps
      selected_eq maps_eq backSelected_eq backMaps_eq)
    (curves canonicalCurves : VectorData RationalCurve 4)
    (curves_eq : ∀ side, curves side = segment (vertices side) (vertices (Quadrant.next side)))
    (canonicalCurves_eq : ∀ side, canonicalCurves side = diamondSide side)
    (wholePreparations : DependentVector (fun side : Quadrant => Prepared (curves side) 0 1))
    (wholeCanonicalPreparations : DependentVector (fun side : Quadrant => Prepared (canonicalCurves side) 0 1))
    (sourcePreparations : PreparationBank vertices sources curves)
    (projectedPreparations : ProjectedPreparationBank vertices sources curves maps)
    (canonicalPreparations : PreparationBank preimages targets canonicalCurves)
    (normalized : ParameterBank vertices sources) (minima : FloorBank vertices sources)
    (normalized_eq : ∀ source : Occurrence vertices sources,
      (normalized.get source.1) source.2 = Parameter.normalize ((maps.get source.1) source.2)
        (cellAt (sources.get source.1) source.2).lower (cellAt (sources.get source.1) source.2).upper)
    (minima_eq : ∀ source : Occurrence vertices sources,
      (minima.get source.1) source.2 = floor ((selected.get source.1) source.2)
        (vertices source.1) (vertices (Quadrant.next source.1)) (cellAt (sources.get source.1) source.2))
    (wholePrograms wholeCanonicalPrograms : VectorData RefinementProgram 4)
    (sourcePrograms : ProgramBank vertices sources) (canonicalPrograms : ProgramBank preimages targets)
    (parameter : Rational) (parameterPositive : 0 < parameter)
    (wholeAdmitted : ∀ side, (wholePrograms side).Admits ((wholePreparations.get side).turningCoefficient parameter))
    (wholeCanonicalAdmitted : ∀ side, (wholeCanonicalPrograms side).Admits
      ((wholeCanonicalPreparations.get side).turningCoefficient parameter))
    (sourceAdmitted : ∀ source : Occurrence vertices sources, ((sourcePrograms.get source.1) source.2).Admits
      (((sourcePreparations.get source.1).get source.2).turningCoefficient parameter))
    (canonicalAdmitted : ∀ target : Occurrence preimages targets, ((canonicalPrograms.get target.1) target.2).Admits
      (((canonicalPreparations.get target.1).get target.2).turningCoefficient parameter))
    (wholeObservations : DependentVector (fun side : Quadrant => (wholePrograms side).Observation))
    (wholeCanonicalObservations : DependentVector (fun side : Quadrant => (wholeCanonicalPrograms side).Observation))
    (sourceObservations : ObservationBank vertices sources sourcePrograms)
    (canonicalObservations : ObservationBank preimages targets canonicalPrograms)
    (sourceFolds pairedFolds canonicalFolds : VectorData CoherentNamed 4)
    (sourceFoldsOriginal : ∀ side, sourceFolds side = Sum.sumList
      (List.ofFn fun entry => ((sourceObservations.get side).get entry).output))
    (pairedFoldsOriginal : ∀ side, pairedFolds side = Sum.sumList
      (List.ofFn fun entry : Fin (sources.get side).count =>
        let target := bijection.forward ⟨side, entry⟩
        ((canonicalObservations.get target.1).get target.2).output))
    (canonicalFoldsOriginal : ∀ side, canonicalFolds side = Sum.sumList
      (List.ofFn fun entry => ((canonicalObservations.get side).get entry).output))
    (sourceGeometricFolds canonicalGeometricFolds : VectorData GeometricApproximation 4)
    (sourceGeometricFoldsOriginal : ∀ side, sourceGeometricFolds side = Sum.geometricList
      (List.ofFn fun entry => ((sourceObservations.get side).get entry).geometric))
    (canonicalGeometricFoldsOriginal : ∀ side, canonicalGeometricFolds side = Sum.geometricList
      (List.ofFn fun entry => ((canonicalObservations.get side).get entry).geometric))
    (first last pairedOutput canonicalOutput : CoherentNamed)
    (firstOriginal : first = Sum.sumList (List.ofFn fun side => (wholeObservations.get side).output))
    (lastOriginal : last = Sum.sumList (List.ofFn fun side => (wholeCanonicalObservations.get side).output))
    (pairedOutputOriginal : pairedOutput = Sum.sumList
      (((occurrences vertices sources).map bijection.forward).map fun entry =>
        ((canonicalObservations.get entry.1).get entry.2).output))
    (canonicalOutputOriginal : canonicalOutput = Sum.sumList
      ((occurrences preimages targets).map fun entry => ((canonicalObservations.get entry.1).get entry.2).output))
    (pairedGeometric canonicalGeometric : GeometricApproximation)
    (pairedGeometricOriginal : pairedGeometric = Sum.geometricList
      (((occurrences vertices sources).map bijection.forward).map fun entry =>
        ((canonicalObservations.get entry.1).get entry.2).geometric))
    (canonicalGeometricOriginal : canonicalGeometric = Sum.geometricList
      ((occurrences preimages targets).map fun entry => ((canonicalObservations.get entry.1).get entry.2).geometric)) :
    RefinementProgram.OutputSumComparison (List.ofFn fun side => wholePrograms side)
      (List.ofFn fun side => wholeCanonicalPrograms side) := by
  let sides := List.ofFn fun side : Quadrant => side
  let canonicalAt := fun entry : Occurrence preimages targets => (canonicalPrograms.get entry.1) entry.2
  let canonicalHead := fun entry : Occurrence preimages targets =>
    ((canonicalObservations.get entry.1).get entry.2).output
  let canonicalView := fun entry : Occurrence preimages targets =>
    ((canonicalObservations.get entry.1).get entry.2).geometric
  let canonicalCompared := fun entry : Occurrence preimages targets =>
    ((canonicalObservations.get entry.1).get entry.2).comparison
  let pairedWord := (occurrences vertices sources).map bijection.forward
  let canonicalWord := occurrences preimages targets
  let pairedRows := vectorOfFn fun side : Quadrant =>
    List.ofFn fun entry : Fin (sources.get side).count => bijection.forward ⟨side, entry⟩
  let canonicalRows := vectorOfFn fun side : Quadrant =>
    List.ofFn fun entry : Fin (targets.get side).count => (⟨side, entry⟩ : Occurrence preimages targets)
  have pairedOrder : pairedWord = sides.flatMap (fun side => pairedRows side) :=
    occurrences_map vertices sources bijection.forward pairedRows (fun side => vectorOfFn_apply _ side)
  have canonicalOrder : canonicalWord = sides.flatMap (fun side => canonicalRows side) :=
    (Map.map_id canonicalWord).symm.trans
      (occurrences_map preimages targets id canonicalRows (fun side => vectorOfFn_apply _ side))
  have forwardOriginal (entry : Occurrence vertices sources) :
      bijection.forward entry = mapOccurrence map.matrix positive vertices preimages original
        sources targets selected maps selected_eq maps_eq entry :=
    (congrArg (fun retained : ListBijection (occurrences vertices sources) (occurrences preimages targets) =>
      retained.forward entry) bijection_eq).trans
        (pairingOfTables_forward map inverse inverse_eq positive vertices preimages original inverseOriginal
          sources targets selected maps backSelected backMaps selected_eq maps_eq backSelected_eq backMaps_eq entry)
  let radial := paired_rows_ofObservations map inverse inverse_eq positive vertices preimages original inverseOriginal
    sources targets selected maps selected_eq maps_eq bijection.forward forwardOriginal curves canonicalCurves
    curves_eq canonicalCurves_eq sourcePreparations projectedPreparations canonicalPreparations normalized minima
    normalized_eq minima_eq sourcePrograms canonicalPrograms parameter parameterPositive
    sourceAdmitted canonicalAdmitted
    sourceObservations canonicalObservations sourceFolds pairedFolds sourceFoldsOriginal pairedFoldsOriginal
  let sourcePartition := partition_rows_ofObservations vertices sources curves wholePreparations sourcePreparations
    wholePrograms sourcePrograms parameter wholeAdmitted sourceAdmitted wholeObservations sourceObservations
    sourceFolds sourceGeometricFolds sourceFoldsOriginal sourceGeometricFoldsOriginal
  let canonicalPartition := partition_rows_ofObservations preimages targets canonicalCurves
    wholeCanonicalPreparations canonicalPreparations wholeCanonicalPrograms canonicalPrograms parameter
    wholeCanonicalAdmitted canonicalAdmitted wholeCanonicalObservations canonicalObservations canonicalFolds
    canonicalGeometricFolds canonicalFoldsOriginal canonicalGeometricFoldsOriginal
  have pairedRowsOriginal (side : Quadrant) :
      pairedFolds side = RefinementProgram.outputSum ((pairedRows side).map canonicalAt) := by
    have heads : (pairedRows side).map canonicalHead = List.ofFn
        (fun entry : Fin (sources.get side).count => canonicalHead (bijection.forward ⟨side, entry⟩)) := by
      rewrite [vectorOfFn_apply]
      exact map_ofFn
    exact ((pairedFoldsOriginal side).trans (congrArg Sum.sumList heads.symm)).trans
      (canonicalObservations.output_fold_original (pairedRows side))
  have canonicalRowsOriginal (side : Quadrant) :
      canonicalFolds side = RefinementProgram.outputSum ((canonicalRows side).map canonicalAt) := by
    have heads : (canonicalRows side).map canonicalHead =
        List.ofFn (fun entry : Fin (targets.get side).count => canonicalHead ⟨side, entry⟩) := by
      rewrite [vectorOfFn_apply]
      exact map_ofFn
    exact ((canonicalFoldsOriginal side).trans (congrArg Sum.sumList heads.symm)).trans
      (canonicalObservations.output_fold_original (canonicalRows side))
  have firstPrograms : first = RefinementProgram.outputSum (List.ofFn fun side => wholePrograms side) :=
    firstOriginal.trans (RefinementProgram.outputSum_ofFn_heads wholePrograms
      (fun side => (wholeObservations.get side).output) (fun side => (wholeObservations.get side).output_original))
  have lastPrograms : last = RefinementProgram.outputSum (List.ofFn fun side => wholeCanonicalPrograms side) :=
    lastOriginal.trans (RefinementProgram.outputSum_ofFn_heads wholeCanonicalPrograms
      (fun side => (wholeCanonicalObservations.get side).output)
      (fun side => (wholeCanonicalObservations.get side).output_original))
  have firstMapped : first = RefinementProgram.outputSum (sides.map fun side => wholePrograms side) :=
    firstPrograms.trans (congrArg RefinementProgram.outputSum map_ofFn.symm)
  have lastMapped : last = RefinementProgram.outputSum (sides.map fun side => wholeCanonicalPrograms side) :=
    lastPrograms.trans (congrArg RefinementProgram.outputSum map_ofFn.symm)
  have pairedPrograms : pairedOutput = RefinementProgram.outputSum
      ((sides.flatMap fun side => pairedRows side).map canonicalAt) :=
    (pairedOutputOriginal.trans (canonicalObservations.output_fold_original pairedWord)).trans
      (congrArg (fun word => RefinementProgram.outputSum (word.map canonicalAt)) pairedOrder)
  have canonicalProgramsOriginal : canonicalOutput = RefinementProgram.outputSum
      ((sides.flatMap fun side => canonicalRows side).map canonicalAt) :=
    (canonicalOutputOriginal.trans (canonicalObservations.output_fold_original canonicalWord)).trans
      (congrArg (fun word => RefinementProgram.outputSum (word.map canonicalAt)) canonicalOrder)
  let source := RefinementProgram.outputSum_flatMap_compare_ofObservations wholePrograms
    (fun side => pairedRows side) canonicalAt (fun side => (wholeObservations.get side).output) canonicalHead
    (fun side => (wholeObservations.get side).output_original)
    (fun entry => ((canonicalObservations.get entry.1).get entry.2).output_original)
    pairedFolds pairedRowsOriginal (fun side =>
      let paired := radial.get side
      have sourceOriginal : paired.first = sourceFolds side := paired.source_eq.trans
        ((sourceFoldsOriginal side).trans (RefinementProgram.outputSum_ofFn_heads
          (fun entry => (sourcePrograms.get side) entry)
          (fun entry => ((sourceObservations.get side).get entry).output)
          (fun entry => ((sourceObservations.get side).get entry).output_original))).symm
      have targetOriginal : paired.last = pairedFolds side := paired.target_eq.trans
        ((pairedFoldsOriginal side).trans (RefinementProgram.outputSum_ofFn_heads
          (fun entry : Fin (sources.get side).count => canonicalAt (bijection.forward ⟨side, entry⟩))
          (fun entry => canonicalHead (bijection.forward ⟨side, entry⟩))
          (fun entry => ((canonicalObservations.get (bijection.forward ⟨side, entry⟩).1).get
            (bijection.forward ⟨side, entry⟩).2).output_original))).symm
      (sourcePartition.get side).trans (paired.onOutputs (sourceFolds side) (pairedFolds side)
        sourceOriginal targetOriginal)) sides first pairedOutput firstMapped pairedPrograms
  let canonical := RefinementProgram.outputSum_flatMap_compare_ofObservations wholeCanonicalPrograms
    (fun side => canonicalRows side) canonicalAt (fun side => (wholeCanonicalObservations.get side).output)
    canonicalHead (fun side => (wholeCanonicalObservations.get side).output_original)
    (fun entry => ((canonicalObservations.get entry.1).get entry.2).output_original)
    canonicalFolds canonicalRowsOriginal (fun side => canonicalPartition.get side)
    sides last canonicalOutput lastMapped canonicalProgramsOriginal
  let pairedMeaning := Sum.equivalent_geometric_ofHeadComparisons canonicalHead canonicalView canonicalCompared
    pairedWord pairedOutput pairedGeometric pairedOutputOriginal pairedGeometricOriginal
  let canonicalMeaning := Sum.equivalent_geometric_ofHeadComparisons canonicalHead canonicalView canonicalCompared
    canonicalWord canonicalOutput canonicalGeometric canonicalOutputOriginal canonicalGeometricOriginal
  have order : List.Perm pairedWord canonicalWord :=
    bijection.map_forward_perm (occurrences_nodup vertices sources) (occurrences_nodup preimages targets)
  have samples : NamedEquivalent pairedGeometric.toApproximation.toNamed
      canonicalGeometric.toApproximation.toNamed := by
    apply Purelib.Approximation.Gaussian.Sequence.Name.Equivalence.approximationEquivalent_toNamed
    apply Purelib.Approximation.Gaussian.Sequence.Equivalence.approximationEquivalentOfSamplesEq
    intro stage
    change pairedGeometric.sample stage = canonicalGeometric.sample stage
    have firstSample := (congrArg (fun value : GeometricApproximation => value.sample stage)
      pairedGeometricOriginal).trans
        ((Sum.geometricList_sample (pairedWord.map canonicalView) stage).trans
          (congrArg Purelib.Data.Gaussian.Norm.Sum.Basic.gaussianSum
            (Map.map_map (fun value : GeometricApproximation => value.sample stage) canonicalView pairedWord)))
    have lastSample := (congrArg (fun value : GeometricApproximation => value.sample stage)
      canonicalGeometricOriginal).trans
        ((Sum.geometricList_sample (canonicalWord.map canonicalView) stage).trans
          (congrArg Purelib.Data.Gaussian.Norm.Sum.Basic.gaussianSum
            (Map.map_map (fun value : GeometricApproximation => value.sample stage) canonicalView canonicalWord)))
    exact firstSample.trans ((Purelib.Data.Gaussian.Norm.Sum.Basic.gaussianSum_map_perm
      (fun entry => (canonicalView entry).sample stage) order).trans lastSample.symm)
  let reordered := pairedMeaning.trans (samples.trans canonicalMeaning.symm)
  let before := source.onOutputs first pairedOutput
    (source.source_eq.trans firstMapped.symm) (source.target_eq.trans pairedPrograms.symm)
  let after := canonical.onOutputs last canonicalOutput
    (canonical.source_eq.trans lastMapped.symm) (canonical.target_eq.trans canonicalProgramsOriginal.symm)
  exact RefinementProgram.OutputSumComparison.ofOutputs first last firstPrograms lastPrograms
    (before.trans (reordered.trans after.symm))

/-- The observed period constructor retains both complete supplied whole-output objects exactly. -/
theorem full_period_compare_ofObservations_original (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ side, vertices side = imageVertices map.matrix side)
    (inverseOriginal : ∀ side, preimages side = imageVertices inverse.matrix side)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages)
    (selected : QuadrantBank vertices sources) (maps : ParameterBank vertices sources)
    (backSelected : QuadrantBank preimages targets) (backMaps : ParameterBank preimages targets)
    (selected_eq : QuadrantReadback vertices sources selected)
    (maps_eq : ParameterReadback vertices sources selected maps)
    (backSelected_eq : QuadrantReadback preimages targets backSelected)
    (backMaps_eq : ParameterReadback preimages targets backSelected backMaps)
    (bijection : ListBijection (occurrences vertices sources) (occurrences preimages targets))
    (bijection_eq : bijection = pairingOfTables map inverse inverse_eq positive vertices preimages original
      inverseOriginal sources targets selected maps backSelected backMaps
      selected_eq maps_eq backSelected_eq backMaps_eq)
    (curves canonicalCurves : VectorData RationalCurve 4)
    (curves_eq : ∀ side, curves side = segment (vertices side) (vertices (Quadrant.next side)))
    (canonicalCurves_eq : ∀ side, canonicalCurves side = diamondSide side)
    (wholePreparations : DependentVector (fun side : Quadrant => Prepared (curves side) 0 1))
    (wholeCanonicalPreparations : DependentVector (fun side : Quadrant => Prepared (canonicalCurves side) 0 1))
    (sourcePreparations : PreparationBank vertices sources curves)
    (projectedPreparations : ProjectedPreparationBank vertices sources curves maps)
    (canonicalPreparations : PreparationBank preimages targets canonicalCurves)
    (normalized : ParameterBank vertices sources) (minima : FloorBank vertices sources)
    (normalized_eq : ∀ source : Occurrence vertices sources,
      (normalized.get source.1) source.2 = Parameter.normalize ((maps.get source.1) source.2)
        (cellAt (sources.get source.1) source.2).lower (cellAt (sources.get source.1) source.2).upper)
    (minima_eq : ∀ source : Occurrence vertices sources,
      (minima.get source.1) source.2 = floor ((selected.get source.1) source.2)
        (vertices source.1) (vertices (Quadrant.next source.1)) (cellAt (sources.get source.1) source.2))
    (wholePrograms wholeCanonicalPrograms : VectorData RefinementProgram 4)
    (sourcePrograms : ProgramBank vertices sources) (canonicalPrograms : ProgramBank preimages targets)
    (parameter : Rational) (parameterPositive : 0 < parameter)
    (wholeAdmitted : ∀ side, (wholePrograms side).Admits ((wholePreparations.get side).turningCoefficient parameter))
    (wholeCanonicalAdmitted : ∀ side, (wholeCanonicalPrograms side).Admits
      ((wholeCanonicalPreparations.get side).turningCoefficient parameter))
    (sourceAdmitted : ∀ source : Occurrence vertices sources, ((sourcePrograms.get source.1) source.2).Admits
      (((sourcePreparations.get source.1).get source.2).turningCoefficient parameter))
    (canonicalAdmitted : ∀ target : Occurrence preimages targets, ((canonicalPrograms.get target.1) target.2).Admits
      (((canonicalPreparations.get target.1).get target.2).turningCoefficient parameter))
    (wholeObservations : DependentVector (fun side : Quadrant => (wholePrograms side).Observation))
    (wholeCanonicalObservations : DependentVector (fun side : Quadrant => (wholeCanonicalPrograms side).Observation))
    (sourceObservations : ObservationBank vertices sources sourcePrograms)
    (canonicalObservations : ObservationBank preimages targets canonicalPrograms)
    (sourceFolds pairedFolds canonicalFolds : VectorData CoherentNamed 4)
    (sourceFoldsOriginal : ∀ side, sourceFolds side = Sum.sumList
      (List.ofFn fun entry => ((sourceObservations.get side).get entry).output))
    (pairedFoldsOriginal : ∀ side, pairedFolds side = Sum.sumList
      (List.ofFn fun entry : Fin (sources.get side).count =>
        let target := bijection.forward ⟨side, entry⟩
        ((canonicalObservations.get target.1).get target.2).output))
    (canonicalFoldsOriginal : ∀ side, canonicalFolds side = Sum.sumList
      (List.ofFn fun entry => ((canonicalObservations.get side).get entry).output))
    (sourceGeometricFolds canonicalGeometricFolds : VectorData GeometricApproximation 4)
    (sourceGeometricFoldsOriginal : ∀ side, sourceGeometricFolds side = Sum.geometricList
      (List.ofFn fun entry => ((sourceObservations.get side).get entry).geometric))
    (canonicalGeometricFoldsOriginal : ∀ side, canonicalGeometricFolds side = Sum.geometricList
      (List.ofFn fun entry => ((canonicalObservations.get side).get entry).geometric))
    (first last pairedOutput canonicalOutput : CoherentNamed)
    (firstOriginal : first = Sum.sumList (List.ofFn fun side => (wholeObservations.get side).output))
    (lastOriginal : last = Sum.sumList (List.ofFn fun side => (wholeCanonicalObservations.get side).output))
    (pairedOutputOriginal : pairedOutput = Sum.sumList
      (((occurrences vertices sources).map bijection.forward).map fun entry =>
        ((canonicalObservations.get entry.1).get entry.2).output))
    (canonicalOutputOriginal : canonicalOutput = Sum.sumList
      ((occurrences preimages targets).map fun entry => ((canonicalObservations.get entry.1).get entry.2).output))
    (pairedGeometric canonicalGeometric : GeometricApproximation)
    (pairedGeometricOriginal : pairedGeometric = Sum.geometricList
      (((occurrences vertices sources).map bijection.forward).map fun entry =>
        ((canonicalObservations.get entry.1).get entry.2).geometric))
    (canonicalGeometricOriginal : canonicalGeometric = Sum.geometricList
      ((occurrences preimages targets).map fun entry => ((canonicalObservations.get entry.1).get entry.2).geometric)) :
    let retained := full_period_compare_ofObservations
      map inverse inverse_eq positive vertices preimages original inverseOriginal sources targets selected
      maps backSelected backMaps selected_eq maps_eq backSelected_eq backMaps_eq bijection bijection_eq
      curves canonicalCurves curves_eq canonicalCurves_eq wholePreparations wholeCanonicalPreparations
      sourcePreparations projectedPreparations canonicalPreparations normalized minima normalized_eq
      minima_eq wholePrograms wholeCanonicalPrograms sourcePrograms canonicalPrograms parameter
      parameterPositive wholeAdmitted wholeCanonicalAdmitted sourceAdmitted canonicalAdmitted
      wholeObservations wholeCanonicalObservations sourceObservations canonicalObservations sourceFolds
      pairedFolds canonicalFolds sourceFoldsOriginal pairedFoldsOriginal canonicalFoldsOriginal
      sourceGeometricFolds canonicalGeometricFolds sourceGeometricFoldsOriginal
      canonicalGeometricFoldsOriginal first last pairedOutput canonicalOutput firstOriginal lastOriginal
      pairedOutputOriginal canonicalOutputOriginal pairedGeometric canonicalGeometric
      pairedGeometricOriginal canonicalGeometricOriginal
    retained.first = first ∧ retained.last = last := by
  dsimp only [full_period_compare_ofObservations]
  exact ⟨rfl, rfl⟩

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
