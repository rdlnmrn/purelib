module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.FibreMatching.AffineSelection
import Purelib.Curves.Superelliptic.Infinity.Boundary.Grid
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Matching
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation

/-!
# Affine entries of a retained boundary point

Transporting an entry in its fixed matching family retains the paired image
and sample program at the identified position. The two image channels give the
original root index of equal entries in the same component.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

namespace ComponentPoint

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {requested : Nat}
  {endpoint : Subdivision.Endpoint}

/-- The complete original affine-entry family over one retained point matching.

All roots, inputs, radicand, ordinary frame, Family, outputs and localization
are the same Point cache's original owners. This is the existing matching
entry in its actual reciprocal or higher branch, with no preparation.
-/
@[expose] def EntryFamily
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (position : Position prepared.components.decomposition) :=
  Matching.Entry entry.matched position

/-- Both original image channels and the same geometric sample value survive entry transport. -/
@[expose] def EntryReadbacks
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    {first last : Position prepared.components.decomposition}
    (original : EntryFamily entry first) (actual : EntryFamily entry last) : Prop :=
  (OuterRadius.AffineSelection.image actual).val = (OuterRadius.AffineSelection.image original).val ∧
    (OuterRadius.AffineSelection.samples actual).val = (OuterRadius.AffineSelection.samples original).val

/-- The same original entry at its identified position with both retained scalar readbacks. -/
@[expose] def EntryAtResult
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (label : Matching.Label entry.roots)
    (original : EntryFamily entry (Matching.position entry.matched label))
    (position : Position prepared.components.decomposition) :=
  {actual : EntryFamily entry position // EntryReadbacks entry original actual}

/-- Transport in the fixed original entry family preserves its complete paired image value. -/
private theorem entry_image_cast
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    {first last : Position prepared.components.decomposition} (same : first = last)
    (original : EntryFamily entry first) :
    (OuterRadius.AffineSelection.image
      (Eq.mp (congrArg (EntryFamily entry) same) original)).val =
        (OuterRadius.AffineSelection.image original).val := by
  cases same
  rfl

/-- Transport in the fixed original entry family preserves the same geometric sample program. -/
private theorem entry_samples_cast
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    {first last : Position prepared.components.decomposition} (same : first = last)
    (original : EntryFamily entry first) :
    (OuterRadius.AffineSelection.samples
      (Eq.mp (congrArg (EntryFamily entry) same) original)).val =
        (OuterRadius.AffineSelection.samples original).val := by
  cases same
  rfl

/-- Read and transport one actual saved affine selection at its original label.

The exact family and result views retain the complete original owners.
The two scalar transport laws are proved before this rich result is formed;
its only value is the same supplied entry after the original index cast.
No localization, selection, matching or sample program is prepared here.
-/
def entryAt
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (label : Matching.Label entry.roots)
    (original : EntryFamily entry (Matching.position entry.matched label))
    (position : Position prepared.components.decomposition)
    (same : Matching.position entry.matched label = position) :
    EntryAtResult entry label original position :=
  ⟨Eq.mp (congrArg (EntryFamily entry) same) original,
    entry_image_cast entry same original, entry_samples_cast entry same original⟩

/-- The complete original paired-image readback at one supplied cached entry.

This exact proposition retains every original image owner and both channels.
Its name bounds the application interface without adding data or a comparison.
-/
private def EntryImageReadback
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (position : Position prepared.components.decomposition)
    (actual : EntryFamily entry position) : Prop :=
    (OuterRadius.AffineSelection.image
      (sheets := sheets) (curve := curve) (point := entry.point.val)
      (input := Inputs.parameter entry.inputs (Roots.nativeIndex entry.roots position.1 position.2))
      (apart := Inputs.apart entry.inputs (Roots.nativeIndex entry.roots position.1 position.2))
      (unit := (Inputs.get entry.inputs position.1 position.2).geometric)
      (radicand := (Matching.fibre entry.matched).radicand.val)
      (nonzero := (Matching.fibre entry.matched).radicand.property.2)
      (ordinary := (Matching.fibre entry.matched).frame) (family := (Matching.fibre entry.matched).family)
      (outputs := (Matching.fibre entry.matched).outputs) (localized := (Matching.localized entry.matched).val)
      actual).val =
      ComponentCoordinates.image (sheets := sheets) (curve := curve) (prepared := prepared) charts position.1
        (Inputs.parameter entry.inputs (Roots.nativeIndex entry.roots position.1 position.2))
        (inside := Inputs.inside entry.inputs (Roots.nativeIndex entry.roots position.1 position.2) position.1)
        (Inputs.get entry.inputs position.1 position.2)
        (Inputs.apart entry.inputs (Roots.nativeIndex entry.roots position.1 position.2))

/-- The same original base-name comparison at two retained component/native positions. -/
private def EntryBaseComparison
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (first last : Position prepared.components.decomposition) :=
  NamedEquivalent
    (ComponentCoordinates.image (sheets := sheets) (curve := curve) (prepared := prepared) charts first.1
        (Inputs.parameter entry.inputs (Roots.nativeIndex entry.roots first.1 first.2))
        (inside := Inputs.inside entry.inputs (Roots.nativeIndex entry.roots first.1 first.2) first.1)
        (Inputs.get entry.inputs first.1 first.2)
        (Inputs.apart entry.inputs (Roots.nativeIndex entry.roots first.1 first.2))).1.name
    (ComponentCoordinates.image (sheets := sheets) (curve := curve) (prepared := prepared) charts last.1
        (Inputs.parameter entry.inputs (Roots.nativeIndex entry.roots last.1 last.2))
        (inside := Inputs.inside entry.inputs (Roots.nativeIndex entry.roots last.1 last.2) last.1)
        (Inputs.get entry.inputs last.1 last.2)
        (Inputs.apart entry.inputs (Roots.nativeIndex entry.roots last.1 last.2))).1.name

/-- The same original value-name comparison at two retained component/native positions. -/
private def EntryValueComparison
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (first last : Position prepared.components.decomposition) :=
  NamedEquivalent
    (ComponentCoordinates.image (sheets := sheets) (curve := curve) (prepared := prepared) charts first.1
        (Inputs.parameter entry.inputs (Roots.nativeIndex entry.roots first.1 first.2))
        (inside := Inputs.inside entry.inputs (Roots.nativeIndex entry.roots first.1 first.2) first.1)
        (Inputs.get entry.inputs first.1 first.2)
        (Inputs.apart entry.inputs (Roots.nativeIndex entry.roots first.1 first.2))).2.name
    (ComponentCoordinates.image (sheets := sheets) (curve := curve) (prepared := prepared) charts last.1
        (Inputs.parameter entry.inputs (Roots.nativeIndex entry.roots last.1 last.2))
        (inside := Inputs.inside entry.inputs (Roots.nativeIndex entry.roots last.1 last.2) last.1)
        (Inputs.get entry.inputs last.1 last.2)
        (Inputs.apart entry.inputs (Roots.nativeIndex entry.roots last.1 last.2))).2.name

/-- Read the same cached entry's paired image in its original component/native coordinates.

Every original AffineSelection parent is supplied explicitly, including the
same parameter, unit output, radicand, ordinary frame, Family, outputs and
localization. The claim reads its stored Image certificate; no program,
selection, comparison or bank is prepared by this scalar readback.
-/
private theorem entry_image_readback
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (position : Position prepared.components.decomposition)
    (actual : EntryFamily entry position) :
    EntryImageReadback entry position actual := by
  exact (OuterRadius.AffineSelection.image
      (sheets := sheets) (curve := curve) (point := entry.point.val)
      (input := Inputs.parameter entry.inputs (Roots.nativeIndex entry.roots position.1 position.2))
      (apart := Inputs.apart entry.inputs (Roots.nativeIndex entry.roots position.1 position.2))
      (unit := (Inputs.get entry.inputs position.1 position.2).geometric)
      (radicand := (Matching.fibre entry.matched).radicand.val)
      (nonzero := (Matching.fibre entry.matched).radicand.property.2)
      (ordinary := (Matching.fibre entry.matched).frame) (family := (Matching.fibre entry.matched).family)
      (outputs := (Matching.fibre entry.matched).outputs) (localized := (Matching.localized entry.matched).val)
      actual).property

/-- Read the signed point's two stored affine images through its actual native input and unit cache.

The signed label and retained position refer to the same entry.
Transporting that entry keeps the actual image pair and its
original division and inverse programs.
-/
theorem selected_image_eq
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) :
    let position := entry.position.val
    let native := Roots.nativeIndex entry.roots position.1 position.2
    (Matching.get entry.matched entry.label).image.val =
      charts.image position.1 (Inputs.parameter entry.inputs native)
        (Inputs.get entry.inputs position.1 position.2) (Inputs.apart entry.inputs native) := by
  let position := entry.position.val
  let original := Matching.get entry.matched entry.label
  let actual := entryAt entry entry.label original position entry.selected_position
  exact actual.property.1.symm.trans (entry_image_readback entry position actual.val)

/-- The supplied y-name comparison between two actual entries of the same point and component.

Both sides are the original retained paired-image values. This exact type
view adds no comparison or agreement premise beyond the supplied value.
-/
@[expose] def EntryImageValues
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (component : Fin prepared.components.components.length)
    (first last : Fin (prepared.components.component component).2.labels.length)
    (firstEntry : EntryFamily entry ⟨component, first⟩)
    (lastEntry : EntryFamily entry ⟨component, last⟩) :=
  NamedEquivalent
    (OuterRadius.AffineSelection.image
      (sheets := sheets) (curve := curve) (point := entry.point.val)
      (input := Inputs.parameter entry.inputs (Roots.nativeIndex entry.roots component first))
      (apart := Inputs.apart entry.inputs (Roots.nativeIndex entry.roots component first))
      (unit := (Inputs.get entry.inputs component first).geometric)
      (radicand := (Matching.fibre entry.matched).radicand.val)
      (nonzero := (Matching.fibre entry.matched).radicand.property.2)
      (ordinary := (Matching.fibre entry.matched).frame) (family := (Matching.fibre entry.matched).family)
      (outputs := (Matching.fibre entry.matched).outputs) (localized := (Matching.localized entry.matched).val)
      firstEntry).val.2.name
    (OuterRadius.AffineSelection.image
      (sheets := sheets) (curve := curve) (point := entry.point.val)
      (input := Inputs.parameter entry.inputs (Roots.nativeIndex entry.roots component last))
      (apart := Inputs.apart entry.inputs (Roots.nativeIndex entry.roots component last))
      (unit := (Inputs.get entry.inputs component last).geometric)
      (radicand := (Matching.fibre entry.matched).radicand.val)
      (nonzero := (Matching.fibre entry.matched).radicand.property.2)
      (ordinary := (Matching.fibre entry.matched).frame) (family := (Matching.fibre entry.matched).family)
      (outputs := (Matching.fibre entry.matched).outputs) (localized := (Matching.localized entry.matched).val)
      lastEntry).val.2.name

/-- Actual same-component y-image agreement identifies the original parameter-root index at one saved point.

The supplied entries keep their original image and base-comparison caches.
Their same affine point gives the base comparison internally; the paired
image readbacks transport both channels to the existing root-index theorem.
No entry, output, matching or comparison request is prepared here.
-/
theorem entry_indices_eq_of_value
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (component : Fin prepared.components.components.length)
    (first last : Fin (prepared.components.component component).2.labels.length)
    (firstEntry : EntryFamily entry ⟨component, first⟩)
    (lastEntry : EntryFamily entry ⟨component, last⟩)
    (values : EntryImageValues entry component first last firstEntry lastEntry) :
    Roots.nativeIndex entry.roots component first = Roots.nativeIndex entry.roots component last := by
  have firstImage : EntryImageReadback entry ⟨component, first⟩ firstEntry :=
    entry_image_readback entry ⟨component, first⟩ firstEntry
  have lastImage : EntryImageReadback entry ⟨component, last⟩ lastEntry :=
    entry_image_readback entry ⟨component, last⟩ lastEntry
  have canonicalValues : EntryValueComparison entry ⟨component, first⟩ ⟨component, last⟩ :=
    NamedEquivalent.transport
      (congrArg (fun image : CoherentNamed × CoherentNamed => image.2.name) firstImage)
      (congrArg (fun image : CoherentNamed × CoherentNamed => image.2.name) lastImage)
      values
  have canonicalBases : EntryBaseComparison entry ⟨component, first⟩ ⟨component, last⟩ :=
    NamedEquivalent.transport
      (congrArg (fun image : CoherentNamed × CoherentNamed => image.1.name) firstImage)
      (congrArg (fun image : CoherentNamed × CoherentNamed => image.1.name) lastImage)
      (NamedEquivalent.trans
        (OuterRadius.AffineSelection.baseEquivalent
          (sheets := sheets) (curve := curve) (point := entry.point.val)
          (input := Inputs.parameter entry.inputs (Roots.nativeIndex entry.roots component first))
          (apart := Inputs.apart entry.inputs (Roots.nativeIndex entry.roots component first))
          (unit := (Inputs.get entry.inputs component first).geometric)
          (radicand := (Matching.fibre entry.matched).radicand.val)
          (nonzero := (Matching.fibre entry.matched).radicand.property.2)
          (ordinary := (Matching.fibre entry.matched).frame) (family := (Matching.fibre entry.matched).family)
          (outputs := (Matching.fibre entry.matched).outputs) (localized := (Matching.localized entry.matched).val)
          firstEntry)
        (NamedEquivalent.symm
          (OuterRadius.AffineSelection.baseEquivalent
            (sheets := sheets) (curve := curve) (point := entry.point.val)
            (input := Inputs.parameter entry.inputs (Roots.nativeIndex entry.roots component last))
            (apart := Inputs.apart entry.inputs (Roots.nativeIndex entry.roots component last))
            (unit := (Inputs.get entry.inputs component last).geometric)
            (radicand := (Matching.fibre entry.matched).radicand.val)
            (nonzero := (Matching.fibre entry.matched).radicand.property.2)
            (ordinary := (Matching.fibre entry.matched).frame) (family := (Matching.fibre entry.matched).family)
            (outputs := (Matching.fibre entry.matched).outputs) (localized := (Matching.localized entry.matched).val)
            lastEntry)))
  exact Inputs.index_eq_of_images (point := entry.point) (roots := entry.roots) entry.inputs
    component (Roots.nativeIndex entry.roots component first) (Roots.nativeIndex entry.roots component last)
    (Inputs.get entry.inputs component first) (Inputs.get entry.inputs component last) canonicalBases canonicalValues

end ComponentPoint

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
