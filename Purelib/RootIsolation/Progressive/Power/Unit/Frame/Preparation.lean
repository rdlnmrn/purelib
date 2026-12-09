module

public import Purelib.RootIsolation.Progressive.Power.Unit.Frame
public import Purelib.RootIsolation.Progressive.Power.Unit.Owner.Preparation
import Purelib.RootIsolation.Owner.Local.Preparation
public import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
import Purelib.RootIsolation.Power.Localization.Product
import Purelib.RootIsolation.Progressive.Power.Unit.Frame.Comparison
import Purelib.RootIsolation.Track.Newton.Build
public import Purelib.RootIsolation.Owner.Local.Track
import Purelib.RootIsolation.Power.Unit.Source.Preparation
import Purelib.RootIsolation.Power.Unit.Radius
import Purelib.RootIsolation.Power.Unit.Box.Residual
import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Data.Vector.Dependent

/-! # Prepared local owners at their original robust chamber occurrences -/

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Frame.Preparation

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.RootIsolation

/-- Attach an exact saved robust owner to its original chamber-frame index.

The original degree equality supplies the bounded power-family index. Cached
box and clearance readings are transported through the existing frame laws;
the resulting complete owner still belongs to that same original frame. -/
@[expose] def fromOwner {parameter : Canonical} (nonzero : parameter ≠ 0) (unit : normSq parameter = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (index : (robustChamberFrame nonzero unit degree degreeTwo).Index)
    (prepared : Unit.Owner.Preparation.Prepared nonzero unit degree degreeTwo
      (Fin.cast (robustChamberFrame_degree nonzero unit degree degreeTwo) index)) :
    Owner.Local.Preparation.Prepared ((robustChamberFrame nonzero unit degree degreeTwo).owner index) :=
  Owner.Local.Preparation.fromReadback _ prepared.owner.owner.box prepared.owner.owner.clearance.bound
    ((congrArg Owner.Local.Basic.LocalOwner.box prepared.owner.owner_eq).trans
      (robustChamberFrame_owner_box nonzero unit degree degreeTwo index).symm)
    ((congrArg (fun owner => owner.clearance.bound) prepared.owner.owner_eq).trans
      (robustChamberFrame_owner_clearance_bound nonzero unit degree degreeTwo index).symm)

open Purelib
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Bounds
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.RootIsolation.Progressive.Power.Frame.Preparation (Prepared)
open Purelib.Data.Vector (DependentVector)

/-- One original robust source and owner together with its actual Newton track.

The owner retains the complete saved canonical source refinement. Its actual
box is the track ambient, and the full track identity retains the original
Newton builder over the same saved input and elimination certificate.
-/
abbrev OwnerTrack {parameter : Canonical} (nonzero : parameter ≠ 0) (unit : normSq parameter = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (frame : Prepared nonzero degree degreeTwo) (index : Fin degree.value) :=
  (owner : Unit.Owner.Preparation.Prepared nonzero unit degree degreeTwo index) ×
    {value : Track.Basic.WindingOneTrack
        (Power.Gaussian.rootPolynomial parameter degree) owner.owner.owner.box //
      value = Track.Newton.Build.ofInitial frame.input.degreeAtLeastTwo frame.input.squarefree
        frame.elimination owner.owner.owner.initialState}

/-- Build one original robust source, owner and track from the same saved canonical track.

The original source-radius refinement consumes that actual track. Its complete
readback identifies the canonical source; the original owner constructor and
Newton builder then consume the same state and saved elimination.
-/
def prepareOwnerTrack {parameter : Canonical} (nonzero : parameter ≠ 0) (unit : normSq parameter = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (frame : Prepared nonzero degree degreeTwo) (index : Fin degree.value) :
    OwnerTrack nonzero unit degree degreeTwo frame index := by
  let canonical := (frame.track index).val
  let radius := Power.Unit.Radius.unitRobustSourceRadius unit degree degreeTwo
  have positive := Power.Unit.Radius.unitRobustSourceRadius_pos unit degree degreeTwo
  let saved := canonical.refine canonical.initial radius positive
  have same : saved = Power.Unit.Source.unitRobustSourceState nonzero unit degree degreeTwo index :=
    congrArg (fun track : Track.Basic.WindingOneTrack
      (Power.Gaussian.rootPolynomial parameter degree)
      (RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial parameter degree)) =>
      track.refine track.initial radius positive) (frame.track index).property
  let source : Power.Unit.Source.Preparation.Prepared nonzero unit degree degreeTwo index := ⟨saved, same⟩
  let owner := Unit.Owner.Preparation.fromSource nonzero unit degree degreeTwo index source
  let track := Track.Newton.Build.ofInitial frame.input.degreeAtLeastTwo frame.input.squarefree
    frame.elimination owner.owner.owner.initialState
  exact ⟨owner, track, rfl⟩

namespace OwnerTrack

variable {parameter : Canonical} {nonzero : parameter ≠ 0} {unit : normSq parameter = 1}
  {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
  {frame : Prepared nonzero degree degreeTwo} {index : Fin degree.value}

/-- The saved robust Newton track starts in that same saved owner's original box. -/
theorem initial_box (prepared : OwnerTrack nonzero unit degree degreeTwo frame index) :
    prepared.2.val.initial.box = prepared.1.owner.owner.box :=
  congrArg (fun track => track.initial.box) prepared.2.property

/-- The saved track starts in its same original degree-indexed robust unit box. -/
theorem initial_box_original (prepared : OwnerTrack nonzero unit degree degreeTwo frame index) :
    prepared.2.val.initial.box = Power.Unit.Box.unitRobustBox nonzero unit degree degreeTwo index :=
  (OwnerTrack.initial_box prepared).trans
    (congrArg (fun owner => owner.box) prepared.1.owner.owner_eq)

/-- The saved track refines every actual state by the original canonical power-input Newton operation.

The full saved-track identity first exposes its same supplied input and
elimination. Their existing frame readbacks then transport only those original
certificate indices, preserving the current state and positive request.
-/
theorem refine_eq (prepared : OwnerTrack nonzero unit degree degreeTwo frame index)
    (current : State.WindingOne.Basic.WindingOneState (Power.Gaussian.rootPolynomial parameter degree)
      prepared.1.owner.owner.box)
    (epsilon : Purelib.Data.Rat.Fraction.Rational) (positive : 0 < epsilon) :
    prepared.2.val.refine current epsilon positive = Track.Newton.Refinement.refineState
      (Power.Isolation.isolationInput nonzero degree degreeTwo).degreeAtLeastTwo
      (Power.Isolation.isolationInput nonzero degree degreeTwo).squarefree
      (Power.Isolation.isolationInput nonzero degree degreeTwo).elimination current epsilon positive :=
  (congrArg (fun track : Track.Basic.WindingOneTrack
    (Power.Gaussian.rootPolynomial parameter degree) prepared.1.owner.owner.box =>
      track.refine current epsilon positive) prepared.2.property).trans
    (Prepared.refine_eq frame current epsilon positive)

end OwnerTrack

/-- The robust owner stores the same canonical-track refinement evaluated by its preparation. -/
theorem prepareOwnerTrack_source {parameter : Canonical} (nonzero : parameter ≠ 0) (unit : normSq parameter = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (frame : Prepared nonzero degree degreeTwo) (index : Fin degree.value) :
    (prepareOwnerTrack nonzero unit degree degreeTwo frame index).1.source.val =
      (frame.track index).val.refine (frame.track index).val.initial
        (Power.Unit.Radius.unitRobustSourceRadius unit degree degreeTwo)
        (Power.Unit.Radius.unitRobustSourceRadius_pos unit degree degreeTwo) := by
  rfl

/-- One factor-independent robust owner, track, root program and actual output.

The saved source refinement and owner belong to the same original canonical
track occurrence. No phase factor or product selection is needed to retain
these original objects and the CertifiedName's actual state cache.
-/
abbrev RootEntry {parameter : Canonical} (nonzero : parameter ≠ 0) (unit : normSq parameter = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (frame : Prepared nonzero degree degreeTwo) (index : Fin degree.value) :=
  (owned : OwnerTrack nonzero unit degree degreeTwo frame index) ×
    (program : CoherentRoot.CertifiedName owned.2.val) ×
      {value : GeometricApproximation // value = program.geometric}

namespace RootEntry

variable {parameter : Canonical} {nonzero : parameter ≠ 0} {unit : normSq parameter = 1}
  {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
  {frame : Prepared nonzero degree degreeTwo} {index : Fin degree.value}

/-- Read the original saved source, owner and actual Newton track. -/
@[expose] def owned (entry : RootEntry nonzero unit degree degreeTwo frame index) :
    OwnerTrack nonzero unit degree degreeTwo frame index := entry.1

/-- Read the same original root certificate and its retained state cache. -/
@[expose] def program (entry : RootEntry nonzero unit degree degreeTwo frame index) :
    CoherentRoot.CertifiedName entry.owned.2.val := entry.2.1

/-- Read the same stored output of the retained original root certificate. -/
@[expose] def output (entry : RootEntry nonzero unit degree degreeTwo frame index) :
    {value : GeometricApproximation // value = entry.program.geometric} := entry.2.2

/-- Every original robust output observation pays the same one-over-32 power residual.

The saved certificate observation remains in its actual initial square.
The original owner-track readback identifies that square with the same
robust unit box; its existing polynomial residual law supplies the bound.
-/
theorem sample_power_residual_le
    (entry : RootEntry nonzero unit degree degreeTwo frame index) (stage : Nat) :
    normSq (entry.output.val.sample stage ^ degree.value - parameter) ≤
      (1 / 32 : Purelib.Data.Rat.Fraction.Rational) := by
  have sampleRead : entry.output.val.sample stage = entry.program.approximation.sample stage :=
    congrArg (fun value : GeometricApproximation => value.sample stage) entry.output.property
  have initialInside := Eq.mpr (congrArg entry.owned.2.val.initial.box.Contains sampleRead)
    (entry.program.sample_initial_inside stage)
  have inside := Eq.mp (congrArg (fun box : Geometry.Rational.Box =>
    box.Contains (entry.output.val.sample stage)) (OwnerTrack.initial_box_original entry.owned)) initialInside
  have residual := Power.Unit.Box.Residual.unitRobustBox_residual_le nonzero unit degree degreeTwo index inside
  exact (congrArg normSq (Power.Gaussian.rootPolynomial_eval parameter
    (entry.output.val.sample stage) degree)).symm.trans_le residual

end RootEntry

/-- Materialize the factor-independent prefix of one original robust product entry.

The original source and owner are built once, followed by the same Newton
track, CertifiedName and geometric output. Product selection is a later stage
and consumes this complete supplied prefix without rebuilding it.
-/
def prepareRoot {parameter : Canonical} (nonzero : parameter ≠ 0) (unit : normSq parameter = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (frame : Prepared nonzero degree degreeTwo) (index : Fin degree.value) :
    RootEntry nonzero unit degree degreeTwo frame index :=
  let owned := prepareOwnerTrack nonzero unit degree degreeTwo frame index
  let ambient := owned.1.owner.owner.box
  let track : Track.Basic.WindingOneTrack
      (Power.Gaussian.rootPolynomial parameter degree) ambient := owned.2.val
  let program := CoherentRoot.certifiedName (ambient := ambient) track frame.input.degreePositive
  let output := program.geometric
  ⟨owned, program, output, rfl⟩

/-- A stored dependent vector of factor-independent robust root entries. -/
abbrev Roots {parameter : Canonical} (nonzero : parameter ≠ 0) (unit : normSq parameter = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value) (frame : Prepared nonzero degree degreeTwo) :=
  DependentVector (fun index : Fin degree.value => RootEntry nonzero unit degree degreeTwo frame index)

/-- Materialize the original robust root prefixes before a common phase factor is selected. -/
def prepareRoots {parameter : Canonical} (nonzero : parameter ≠ 0) (unit : normSq parameter = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value) (frame : Prepared nonzero degree degreeTwo) :
    Roots nonzero unit degree degreeTwo frame :=
  DependentVector.ofFn (fun index : Fin degree.value => prepareRoot nonzero unit degree degreeTwo frame index)

namespace Roots

/-- Read a stored root prefix at its same original power-degree occurrence. -/
@[expose] def get {parameter : Canonical} {nonzero : parameter ≠ 0} {unit : normSq parameter = 1}
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {frame : Prepared nonzero degree degreeTwo}
    (roots : Roots nonzero unit degree degreeTwo frame) (index : Fin degree.value) :
    RootEntry nonzero unit degree degreeTwo frame index := DependentVector.get roots index

end Roots

/-- One saved robust root program, output and product at its original canonical family occurrence.

This structure retains its original owner/track, one CertifiedName with its
state cache, one geometric output, and the original product equation and
selection. The selected index is proved equal to the same canonical entry's
already retained product index; no action or owner certificate is supplied.
-/
structure ProductEntry {parameter : Canonical} (nonzero : parameter ≠ 0) (unit : normSq parameter = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (frame : Prepared nonzero degree degreeTwo) (roots : CoherentRoot.Family frame.isolation.tracks)
    (factor : GeometricApproximation) (canonical : Prepared.Products frame roots factor) (index : Fin degree.value)
    where
  /-- The same original robust source, owner and track retained by this entry. -/
  owned : OwnerTrack nonzero unit degree degreeTwo frame index
  /-- The actual original CertifiedName and its shared root-state cache. -/
  program : CoherentRoot.CertifiedName owned.2.val
  /-- The same stored geometric output of that actual retained root certificate. -/
  output : {value : GeometricApproximation // value = program.geometric}
  /-- The actual stored product with the same supplied common factor. -/
  product : {value : GeometricApproximation // value = output.val.mul factor}
  /-- The original saved power equation of the same stored product. -/
  equation : Provenance.Power.PowerIdentity
    (CoherentNamed.ofApproximation product.val.toApproximation) degree.value parameter
  /-- The computed localization selection and its canonical owner-index equality. -/
  selectionData : {selected : frame.localization.RootSelection product.val //
    Power.Localization.ownerIndex selected =
      Power.Localization.ownerIndex (Prepared.Products.selection canonical index)}

namespace ProductEntry

variable {parameter : Canonical} {nonzero : parameter ≠ 0} {unit : normSq parameter = 1}
  {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
  {frame : Prepared nonzero degree degreeTwo} {roots : CoherentRoot.Family frame.isolation.tracks}
  {factor : GeometricApproximation} {canonical : Prepared.Products frame roots factor} {index : Fin degree.value}

/-- Read the same retained factor-independent prefix of this original product entry. -/
@[expose] def root (entry : ProductEntry nonzero unit degree degreeTwo frame roots factor canonical index) :
    RootEntry nonzero unit degree degreeTwo frame index := ⟨entry.owned, entry.program, entry.output⟩

/-- Read the same computed selection after its proof-only original-localization transport. -/
@[expose] def selection (entry : ProductEntry nonzero unit degree degreeTwo frame roots factor canonical index) :
    frame.localization.RootSelection (ProductEntry.product entry).val := entry.selectionData.val

/-- The stored robust and canonical product selections have the same original bounded owner index. -/
theorem ownerIndex_eq (entry : ProductEntry nonzero unit degree degreeTwo frame roots factor canonical index) :
    Power.Localization.ownerIndex (ProductEntry.selection entry) =
      Power.Localization.ownerIndex (Prepared.Products.selection canonical index) := entry.selectionData.property

end ProductEntry

/-- Materialize one robust root/output/product using its original source and the same canonical localization.

The supplied prefix retains the original source, owner, CertifiedName and
geometric output. The default constructs that prefix once at this same index,
then the original selectProduct consumes it. The ambient is the actual
saved owner's box; the original input/elimination and supplied factor remain
actual arguments. The existing product_ownerIndex law derives the index proof.
-/
def prepareProduct {parameter : Canonical} (nonzero : parameter ≠ 0) (unit : normSq parameter = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (frame : Prepared nonzero degree degreeTwo) (roots : CoherentRoot.Family frame.isolation.tracks)
    (factor : GeometricApproximation) (canonical : Prepared.Products frame roots factor)
    (factorUnit : Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1)
    (index : Fin degree.value)
    (root : RootEntry nonzero unit degree degreeTwo frame index :=
      prepareRoot nonzero unit degree degreeTwo frame index) :
    ProductEntry nonzero unit degree degreeTwo frame roots factor canonical index := by
  let owned := root.owned
  let ambient := owned.1.owner.owner.box
  let track : Track.Basic.WindingOneTrack
      (Power.Gaussian.rootPolynomial parameter degree) ambient := owned.2.val
  let program := root.program
  let retained := root.output
  let selected := Power.Localization.selectProduct (ambient := ambient) nonzero degreeTwo canonical.1.val
    program retained factor factorUnit
  let selectedAtFrame : frame.localization.RootSelection selected.1.val :=
    Eq.mp (congrArg (fun localized : Residual.Global.Assignment.Preparation
      (Power.Isolation.isolationInput nonzero degree degreeTwo) =>
        localized.RootSelection selected.1.val) canonical.1.property) selected.2.2
  let original := Prepared.Products.get canonical index
  have same := product_ownerIndex frame owned.1 track (OwnerTrack.initial_box owned) program retained
    (frame.track index).val rfl (frame.root roots index) (Prepared.ProductEntry.output original) factor
    selected.1 (Prepared.ProductEntry.product original) selectedAtFrame (Prepared.Products.selection canonical index)
  exact ⟨owned, program, retained, selected.1, selected.2.1, ⟨selectedAtFrame, same⟩⟩

/-- Product selection retains the exact supplied owner, track, certificate and output prefix. -/
theorem prepareProduct_root {parameter : Canonical} (nonzero : parameter ≠ 0) (unit : normSq parameter = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (frame : Prepared nonzero degree degreeTwo) (roots : CoherentRoot.Family frame.isolation.tracks)
    (factor : GeometricApproximation) (canonical : Prepared.Products frame roots factor)
    (factorUnit : Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1)
    (index : Fin degree.value) (root : RootEntry nonzero unit degree degreeTwo frame index) :
    (prepareProduct nonzero unit degree degreeTwo frame roots factor canonical factorUnit index root).root = root := by
  rcases root with ⟨owned, program, output⟩
  rfl

/-- A materialized dependent vector of the same original robust product entries.

Its canonical Family and canonical Products remain the original supplied
parents. The view adds no nominal owner and retains each entry's original
degree occurrence, robust ambient and full product selection.
-/
abbrev Products {parameter : Canonical} (nonzero : parameter ≠ 0) (unit : normSq parameter = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (frame : Prepared nonzero degree degreeTwo) (roots : CoherentRoot.Family frame.isolation.tracks)
    (factor : GeometricApproximation) (canonical : Prepared.Products frame roots factor) :=
  DependentVector (fun index : Fin degree.value => ProductEntry nonzero unit degree degreeTwo
    frame roots factor canonical index)

/-- Materialize the original robust entries using the same frame, Family, canonical products and common factor.

Each callback consumes the already saved canonical localization and its
supplied robust root prefix. The default preserves the original interleaved
root-prefix/product order; a retained lookup supplies pre-phase entries
without rebuilding them. The complete product entries are stored.
-/
def prepareProducts {parameter : Canonical} (nonzero : parameter ≠ 0) (unit : normSq parameter = 1)
    (degree : RootDegree) (degreeTwo : 2 ≤ degree.value)
    (frame : Prepared nonzero degree degreeTwo) (roots : CoherentRoot.Family frame.isolation.tracks)
    (factor : GeometricApproximation) (canonical : Prepared.Products frame roots factor)
    (factorUnit : Provenance.Power.PowerIdentity
      (CoherentNamed.ofApproximation factor.toApproximation) degree.value 1)
    (preparedRoots : (index : Fin degree.value) → RootEntry nonzero unit degree degreeTwo frame index :=
      fun index => prepareRoot nonzero unit degree degreeTwo frame index) :
    Products nonzero unit degree degreeTwo frame roots factor canonical :=
  DependentVector.ofFn (fun index : Fin degree.value =>
    prepareProduct nonzero unit degree degreeTwo frame roots factor canonical factorUnit index (preparedRoots index))

namespace Products

/-- Read an actual saved robust entry at its same original power-degree index. -/
@[expose] def get {parameter : Canonical} {nonzero : parameter ≠ 0} {unit : normSq parameter = 1}
    {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {frame : Prepared nonzero degree degreeTwo} {roots : CoherentRoot.Family frame.isolation.tracks}
    {factor : GeometricApproximation} {canonical : Prepared.Products frame roots factor}
    (products : Products nonzero unit degree degreeTwo frame roots factor canonical) (index : Fin degree.value) :
    ProductEntry nonzero unit degree degreeTwo frame roots factor canonical index := DependentVector.get products index

end Products

end Purelib.RootIsolation.Progressive.Power.Unit.Frame.Preparation
