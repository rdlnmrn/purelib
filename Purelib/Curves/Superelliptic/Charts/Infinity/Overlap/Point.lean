module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Overlap
import Purelib.RootIsolation.Power.Localization
import Purelib.RootIsolation.Power.Track.Value
import Purelib.RootIsolation.Track.Comparison.Refinement
import Purelib.RootIsolation.Track.Rebase
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence

open Purelib.RootIsolation.Power

/-!
# Automatic ordinary overlaps at original nonzero infinity parameters

The actual affine y samples satisfy the original exact affine fibre
equation. One retained isolation selects their original ordinary owner.
The same owner continues from its paid inverse source state, and its strict
interior comparison computes a cofinal floor for the original y samples.
The affine x tail is the exact observation center. Both containments and
the ordinary inverse cache are constructed from that same retained data.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Overlap

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Riemann.RootContinuation
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods (ObservationNeighborhood)
open Purelib.Geometry.Rational (Box)

variable {sheets : Nat}

/-- Original infinity unit caches, a selected ordinary label and their certified overlap at a nonzero exact parameter.

The dependent pair retains the actual unit cache family and original curve
owners. Its ordinary observation is the original inverse-power affine x
point, whose nonzero polynomial value follows from the infinity region.
The overlap contains its actual retained floor and ordinary inverse caches.
-/
@[expose] def AtPoint (curve : Curve sheets) (sheet : Fin sheets) (point : Gaussian.Basic.Canonical)
    (inside : (curve.infinityInverseCoordinates sheet).box.Contains point) (nonzero : point ≠ 0) : Type 1 :=
  (coordinate : (curve.infinityInverseCoordinates sheet).Progressive
    (GeometricApproximation.exact point) (fun _ => inside)) ×
  (ordinarySheet : Fin sheets) ×
  Overlap curve sheet (GeometricApproximation.exact point) (fun _ => inside) coordinate
    (GeometricApproximation.exactPossibleApart point nonzero) (point ^ curve.infinityBasePower)⁻¹
    (Infinity.affine_parameter_nonzero curve sheet point inside nonzero) ordinarySheet

namespace AtPoint

variable {curve : Curve sheets} {sheet : Fin sheets} {point : Gaussian.Basic.Canonical}
  {inside : (curve.infinityInverseCoordinates sheet).box.Contains point} {nonzero : point ≠ 0}

/-- Project the complete original infinity unit cache family retained in the point overlap. -/
@[expose] def coordinate (prepared : AtPoint curve sheet point inside nonzero) :
    (curve.infinityInverseCoordinates sheet).Progressive (GeometricApproximation.exact point) (fun _ => inside) :=
  prepared.1

/-- The selected original ordinary fibre label at the actual reconstructed affine observation. -/
@[expose] def ordinarySheet (prepared : AtPoint curve sheet point inside nonzero) : Fin sheets := prepared.2.1

/-- Project the actual overlap floor, source containments and original ordinary inverse cache family. -/
@[expose] def overlap (prepared : AtPoint curve sheet point inside nonzero) :
    Overlap curve sheet (GeometricApproximation.exact point) (fun _ => inside) prepared.coordinate
      (GeometricApproximation.exactPossibleApart point nonzero) (point ^ curve.infinityBasePower)⁻¹
      (Infinity.affine_parameter_nonzero curve sheet point inside nonzero) prepared.ordinarySheet := prepared.2.2

set_option genInjectivity false in
/-- Retained source and late-evaluated base streams before ordinary sheet selection. -/
structure PreparedStreams (readBase : Unit → GeometricApproximation) (source : GeometricApproximation) : Type 1 where
  /-- The actual source stream retained before the ordinary owner selection. -/
  actualSource : {value : GeometricApproximation // value = source}
  /-- The actual base stream produced by the supplied late reader. -/
  base : {value : GeometricApproximation // value = readBase ()}

/-- The same selected ordinary bank and paid overlap of two actual affine streams at one exact base observation.

The actual bank is retained with its original default identity. The base
reader is a value argument so its original late production point can be
preserved, or it can read an already-retained base stream without producing it.
-/
@[expose] def PreparedSamples (curve : Curve sheets) (center : Gaussian.Basic.Canonical)
    (nonzero : curve.polynomial.eval center ≠ 0) (readBase : Unit → GeometricApproximation)
    (source : GeometricApproximation) : Type 1 :=
  (streams : PreparedStreams readBase source) ×
  (label : Fin sheets) ×
  ((ordinary : {value : Track.Neighborhood.Coordinates
    (curve.sheetNeighborhoods center nonzero label).2.2 //
      value = curve.sheetInverseCoordinates center nonzero label}) ×
    Overlap.Samples curve center nonzero label ordinary.val streams.base.val streams.actualSource.val)

namespace PreparedSamples

variable {curve : Curve sheets} {center : Gaussian.Basic.Canonical}
  {nonzero : curve.polynomial.eval center ≠ 0} {readBase : Unit → GeometricApproximation}
  {sourceInput : GeometricApproximation}

/-- Read the actual source stream retained before the ordinary owner selection. -/
@[expose] def actualSource (prepared : PreparedSamples curve center nonzero readBase sourceInput) :=
  prepared.1.actualSource

/-- Read the original ordinary sheet owner label selected by the source stream. -/
@[expose] def label (prepared : PreparedSamples curve center nonzero readBase sourceInput) : Fin sheets :=
  prepared.2.1

/-- Read the retained ordinary inverse coordinate bank for the selected owner label. -/
@[expose] def ordinary (prepared : PreparedSamples curve center nonzero readBase sourceInput) :=
  prepared.2.2.1

/-- Read the actual base stream produced by the supplied late reader. -/
@[expose] def base (prepared : PreparedSamples curve center nonzero readBase sourceInput) :=
  prepared.1.base

/-- Read the paid overlap floor, containments and ordinary Progressive cache on both streams. -/
@[expose] def overlap (prepared : PreparedSamples curve center nonzero readBase sourceInput) :=
  prepared.2.2.2

/-- Read the same actual source stream retained before the original selection. -/
@[expose] def source (prepared : PreparedSamples curve center nonzero readBase sourceInput) := prepared.actualSource

/-- Read the retained numerical floor of the same original source comparison. -/
@[expose] def floor (prepared : PreparedSamples curve center nonzero readBase sourceInput) : Nat := prepared.overlap.1

end PreparedSamples

/-- Select the original ordinary owner and pay one shared-source tail from an actual exact-fibre sample program.

The original complete root localization, owner selection, retained original
track and tail comparison keep the same request start and comparison path.
The supplied base reader is called at the original late point, after the
paid source tail has been chosen; all returned caches use that actual stream.
-/
def prepareSamples (curve : Curve sheets) (center : Gaussian.Basic.Canonical)
    (nonzero : curve.polynomial.eval center ≠ 0) (readBase : Unit → GeometricApproximation)
    (source : GeometricApproximation)
    (baseEq : ∀ index, (readBase ()).sample index = center)
    (sourcePower : NamedEquivalent
      (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation source.toApproximation) sheets).name
      (CoherentNamed.Coherence.exact (curve.polynomial.eval center)).name) (start : Nat) :
    {result : PreparedSamples curve center nonzero readBase source // start ≤ result.floor} := by
  let sourceName := CoherentNamed.ofApproximation source.toApproximation
  let fibreInput := Power.Isolation.isolationInput nonzero curve.rootDegree curve.sheetsAtLeastTwo
  let selectionPreparation := Residual.Global.Assignment.Preparation.ofInput fibreInput
  let selected := Power.Localization.selectRoot nonzero curve.rootDegree curve.sheetsAtLeastTwo
    selectionPreparation source sourcePower
  let label : Fin sheets := Power.Localization.ownerIndex selected
  let ordinary := curve.sheetInverseCoordinates center nonzero label
  let originalTrack := (curve.sheetNeighborhoods center nonzero label).2.1
  let retainedTrack := originalTrack.startingAt ordinary.inverse.state
  have selectedName := Sequence.Name.Equivalence.approximationEquivalent_toNamed selected.2
  rw [Power.Localization.ownerTrack_eq_isolatedTrack selected] at selectedName
  have originalSheet := selectedName.trans (curve.sheetValues_isolation_equivalent center nonzero label).symm
  have sourceOriginal : NamedEquivalent sourceName.name (CoherentRoot.named originalTrack).name := by
    apply originalSheet.trans
    rw [← curve.sheetNeighborhoods_sourceValue center nonzero label]
    exact Power.Track.root_equivalent_named nonzero originalTrack
  have retained := Track.Comparison.namedEquivalent_of_initial_refines fibreInput selectionPreparation.elimination
    (.canonical selectionPreparation.elimination) originalTrack retainedTrack ordinary.inverse.refinesInitial
  let floor := Track.Comparison.tail_inside_initial retainedTrack source (sourceOriginal.trans retained) start
  let baseSamples := readBase ()
  have baseInside : ∀ index, ordinary.box.Contains ((baseSamples.tail floor.val).sample index) := by
    intro index
    rw [GeometricApproximation.tail_sample, baseEq]
    exact ordinary.center_inside
  let ordinaryCache := Track.Neighborhood.Coordinates.Progressive.ofInput ordinary
    (baseSamples.tail floor.val) baseInside
  exact ⟨⟨⟨⟨source, rfl⟩, ⟨baseSamples, rfl⟩⟩, label, ⟨⟨ordinary, rfl⟩,
    ⟨floor.val, baseInside, ordinaryCache, floor.property.2⟩⟩⟩, floor.property.1⟩

section Coordinates

variable (curve : Curve sheets) {count : Nat}
  {site : ObservationNeighborhood (curve.infinityPolynomial curve.infinityBasePower) count}
  {ambient : Box}
  {track : Power.Track ((curve.infinityPolynomial curve.infinityBasePower).eval site.center) curve.rootDegree ambient}
  {neighborhood : Track.Neighborhood (curve.infinityPolynomial curve.infinityBasePower)
    curve.rootDegree site track}

/-- Retain actual component unit caches and the same original ordinary selection, sample streams and paid tail. -/
@[expose] def PreparedCoordinates (coordinates : Track.Neighborhood.Coordinates neighborhood)
    (point : Gaussian.Basic.Canonical) (inside : coordinates.box.Contains point) (nonzero : point ≠ 0) : Type 1 :=
  (output : coordinates.Progressive (GeometricApproximation.exact point) (fun _ => inside)) ×
    PreparedSamples curve (point ^ curve.infinityBasePower)⁻¹
      (Infinity.affine_parameter_nonzero_of_unit curve point nonzero (coordinates.parameter_nonzero inside))
      (fun _ => Infinity.progressiveBaseSamples curve (GeometricApproximation.exact point)
        (GeometricApproximation.exactPossibleApart point nonzero))
      (Infinity.valueSamples curve (GeometricApproximation.exact point)
        (GeometricApproximation.exactPossibleApart point nonzero) output.geometric)

/-- Prepare one original unit output and select its actual ordinary owner at a nonzero component parameter.

The actual inverse bank is a value argument. The original affine equation
supplies the exact fibre witness internally; the shared selector and source
tail receive those same sample programs and the original requested start.
-/
def prepareCoordinates (coordinates : Track.Neighborhood.Coordinates neighborhood)
    (point : Gaussian.Basic.Canonical) (inside : coordinates.box.Contains point) (nonzero : point ≠ 0) (start : Nat) :
    {prepared : PreparedCoordinates curve coordinates point inside nonzero // start ≤ prepared.2.floor} := by
  let input := GeometricApproximation.exact point
  let apart := GeometricApproximation.exactPossibleApart point nonzero
  let output := Track.Neighborhood.Coordinates.Progressive.ofInput coordinates input (fun _ => inside)
  let center := (point ^ curve.infinityBasePower)⁻¹
  have fibreNonzero : curve.polynomial.eval center ≠ 0 :=
    Infinity.affine_parameter_nonzero_of_unit curve point nonzero (coordinates.parameter_nonzero inside)
  let source := Infinity.valueSamples curve input apart output.geometric
  let sourceName := CoherentNamed.ofApproximation source.toApproximation
  let originalValue := Infinity.valueOfParameter curve (input.prepared apart) (input.preparedApart apart) output.value
  let originalBase := Infinity.progressiveBase curve input apart
  have sourcePositive := (Name.Coherent.Power.positivePower_respects sourceName originalValue
    (Infinity.valueSamples_equivalent curve input apart output.geometric).symm (sheets - 1)).trans
      ((Infinity.equation_of_unit_samples curve input apart output.geometric
        (fun index => output.sample_power_residual index)).trans
          ((Horner.horner_respects originalBase (CoherentNamed.Coherence.exact center)
            (CoherentNamed.Coherence.exact 0) (CoherentNamed.Coherence.exact 0)
            (Infinity.progressiveBase_exact curve point nonzero apart) (NamedEquivalent.refl _)
            curve.polynomial.coeffs).trans (Horner.polynomialEval_exact curve.polynomial center)))
  have convention := Name.Coherent.Power.positivePower_equivalent_namedPower sourceName (sheets - 1)
  rw [Nat.sub_add_cancel (Nat.le_trans (show (1 : Nat) ≤ 2 by decide) curve.sheetsAtLeastTwo)] at convention
  have sourcePower := convention.symm.trans sourcePositive
  let ordinary := prepareSamples curve center fibreNonzero
    (fun _ => Infinity.progressiveBaseSamples curve input apart) source (by
      intro index
      rw [Infinity.progressiveBaseSamples_sample, GeometricApproximation.exact_sample]) sourcePower start
  exact ⟨⟨output, ordinary.val⟩, ordinary.property⟩

namespace PreparedCoordinates

variable {coordinates : Track.Neighborhood.Coordinates neighborhood}
  {point : Gaussian.Basic.Canonical} {inside : coordinates.box.Contains point} {nonzero : point ≠ 0}

/-- The same prepared point's actual affine y name agrees with its saved ordinary inverse output. -/
def value_equivalent (prepared : PreparedCoordinates curve coordinates point inside nonzero) :
    NamedEquivalent
      (Infinity.valueOfParameter curve
        ((GeometricApproximation.exact point).prepared (GeometricApproximation.exactPossibleApart point nonzero))
        ((GeometricApproximation.exact point).preparedApart (GeometricApproximation.exactPossibleApart point nonzero))
        prepared.1.value).name prepared.2.overlap.2.2.val.value.name := by
  let input := GeometricApproximation.exact point
  let apart := GeometricApproximation.exactPossibleApart point nonzero
  have baseSame := (Infinity.progressiveBase_equivalent curve input apart).transport rfl
    (congrArg (fun actual : GeometricApproximation => actual.toApproximation.toNamed)
      prepared.2.base.property).symm
  have valueSame := (Infinity.valueSamples_equivalent curve input apart prepared.1.geometric).transport rfl
    (congrArg (fun actual : GeometricApproximation => actual.toApproximation.toNamed)
      prepared.2.source.property).symm
  exact Overlap.Samples.equivalent_of_values prepared.2.base.val prepared.2.source.val prepared.2.overlap
    (Infinity.progressiveBase curve input apart)
    (Infinity.valueOfParameter curve (input.prepared apart) (input.preparedApart apart) prepared.1.value)
    baseSame valueSame (Infinity.equation_of_unit_samples curve input apart prepared.1.geometric
      (fun index => prepared.1.sample_power_residual index))

end PreparedCoordinates

end Coordinates

/-- Select the original ordinary owner and compute an overlap floor for the supplied original infinity unit caches.

The exact affine fibre equation supplies one retained root selection. Its
original ordinary inverse state is compared using that same retained
elimination certificate. The resulting floor pays the actual y-tail source
containment, and the exact x-tail center pays parameter containment. The
ordinary cache consumes the retained coordinate bank directly.
-/
def prepare (curve : Curve sheets) (sheet : Fin sheets) (point : Gaussian.Basic.Canonical)
    (inside : (curve.infinityInverseCoordinates sheet).box.Contains point) (nonzero : point ≠ 0)
    (coordinate : (curve.infinityInverseCoordinates sheet).Progressive
      (GeometricApproximation.exact point) (fun _ => inside)) (start : Nat) :
    { prepared : AtPoint curve sheet point inside nonzero //
      start ≤ prepared.overlap.floor ∧ prepared.coordinate = coordinate } := by
  let input := GeometricApproximation.exact point
  let apart := GeometricApproximation.exactPossibleApart point nonzero
  let center := (point ^ curve.infinityBasePower)⁻¹
  have fibreNonzero : curve.polynomial.eval center ≠ 0 :=
    Infinity.affine_parameter_nonzero curve sheet point inside nonzero
  let source := Infinity.progressiveValueSamples curve sheet input (fun _ => inside) coordinate apart
  let sourceName := CoherentNamed.ofApproximation source.toApproximation
  let originalValue := Infinity.progressiveValue curve sheet input (fun _ => inside) coordinate apart
  let originalBase := Infinity.progressiveBase curve input apart
  have sourcePositive := (Name.Coherent.Power.positivePower_respects sourceName originalValue
    (Infinity.progressiveValue_equivalent curve sheet input (fun _ => inside) coordinate apart).symm
    (sheets - 1)).trans
      ((Infinity.progressiveEquation curve sheet input (fun _ => inside) coordinate apart).trans
        ((Horner.horner_respects originalBase (CoherentNamed.Coherence.exact center)
          (CoherentNamed.Coherence.exact 0) (CoherentNamed.Coherence.exact 0)
          (Infinity.progressiveBase_exact curve point nonzero apart) (NamedEquivalent.refl _)
          curve.polynomial.coeffs).trans
            (Horner.polynomialEval_exact curve.polynomial center)))
  have convention := Name.Coherent.Power.positivePower_equivalent_namedPower sourceName (sheets - 1)
  rw [Nat.sub_add_cancel (Nat.le_trans (show (1 : Nat) ≤ 2 by decide) curve.sheetsAtLeastTwo)] at convention
  have sourcePower := convention.symm.trans sourcePositive
  let joined := prepareSamples curve center fibreNonzero
    (fun _ => Infinity.progressiveBaseSamples curve input apart) source (by
      intro index
      rw [Infinity.progressiveBaseSamples_sample, GeometricApproximation.exact_sample]) sourcePower start
  let overlap : Overlap curve sheet input (fun _ => inside) coordinate apart center fibreNonzero joined.val.label :=
    Overlap.Samples.reindex joined.val.ordinary.property joined.val.base.property joined.val.source.property
      joined.val.overlap
  have floorSame := Overlap.Samples.reindex_floor joined.val.ordinary.property joined.val.base.property
    joined.val.source.property joined.val.overlap
  have floorOrder : start ≤ overlap.1 :=
    Eq.mpr (congrArg (fun floor : Nat => start ≤ floor) floorSame) joined.property
  exact ⟨⟨coordinate, joined.val.label, overlap⟩, floorOrder, rfl⟩

/-- Automatic point preparation retains the supplied original infinity unit cache family exactly. -/
theorem prepare_coordinate (curve : Curve sheets) (sheet : Fin sheets) (point : Gaussian.Basic.Canonical)
    (inside : (curve.infinityInverseCoordinates sheet).box.Contains point) (nonzero : point ≠ 0)
    (coordinate : (curve.infinityInverseCoordinates sheet).Progressive
      (GeometricApproximation.exact point) (fun _ => inside)) (start : Nat) :
    (prepare curve sheet point inside nonzero coordinate start).val.coordinate = coordinate :=
  (prepare curve sheet point inside nonzero coordinate start).property.2

/-- Independently retained overlaps at the same original parameter select the same original ordinary fibre label. -/
theorem ordinarySheet_eq (first second : AtPoint curve sheet point inside nonzero) :
    first.ordinarySheet = second.ordinarySheet :=
  first.overlap.ordinarySheet_eq second.overlap
    (Equivalent.refl (GeometricApproximation.exact point).toApproximation)

/-- Construct both original chart cache families and their ordinary overlap from only the nonzero parameter.

The curve's original infinity source supplies its unit cache family. The
shared preparation selects the original ordinary owner and computes both
source containments without a supplied label, floor or reading comparison.
-/
def ofParameter (curve : Curve sheets) (sheet : Fin sheets) (point : Gaussian.Basic.Canonical)
    (inside : (curve.infinityInverseCoordinates sheet).box.Contains point) (nonzero : point ≠ 0) :
    AtPoint curve sheet point inside nonzero :=
  let coordinate := Track.Neighborhood.Coordinates.Progressive.ofInput
    (curve.infinityInverseCoordinates sheet) (GeometricApproximation.exact point) (fun _ => inside)
  (prepare curve sheet point inside nonzero coordinate 0).val

end AtPoint

end Purelib.Curves.Superelliptic.Charts.Infinity.Overlap
