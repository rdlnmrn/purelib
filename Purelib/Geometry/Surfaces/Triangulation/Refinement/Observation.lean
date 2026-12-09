module

import Purelib.Geometry.Surfaces.Triangulation.Refinement
import Purelib.Geometry.Triangles.Metric.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Realization
import Purelib.Geometry.Surfaces.Triangulation.Face.Sector
public import Purelib.Geometry.Surfaces.Triangulation.Refinement.Corner
public import Purelib.Geometry.Triangles.Metric.Sector.Observation
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Map
import Purelib.Integration.CertifiedProgram
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Permutation
import Purelib.Data.List.Append
import Purelib.Data.List.Membership
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Vector.Basic

/-!
# Retained source observations on inherited original corner trees

Each source node keeps its original complete sector observation. A leaf
also certifies the actual inherited Gram form; the target observation is
read from its separately retained face/corner bank. Source soundness uses
the original isometry and actual internal-ray cuts, without evaluating a
surface common parameter or assuming a source comparison.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Refinement.Corner

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold)
open Purelib.Topology.Surface.Triangulation renaming Corner → OwnerCorner
open Purelib.Geometry.Triangles
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Geometric.Coherent

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {surface : Manifold gluing orders} {inputs : VectorData FaceData faceCount}
  {target : Realization surface inputs} {form : Gram Rational}
  {positive : form.Positive} {canonical : Diamond.Source form.determinant}
  {originalWord : List RefinementProgram}
  {comparison : RefinementProgram.OutputSumComparison originalWord canonical.word}
  {outputs : VectorData CoherentNamed 4} {period : CoherentNamed × GeometricApproximation}
  {denominator : Division.Prepared comparison.first}

/-- Retain original source-node observations and the genuine inherited form equation at every actual leaf.

The exact tuple follows the original geometric tree. Every cut stores its
whole-sector observation beside both retained child tuples. A permutation
keeps the same tuple and child order. No source relation is a field.
-/
@[expose] def Observations (positive : form.Positive) (canonical : Diamond.Source form.determinant)
    {originalWord : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison originalWord canonical.word)
    (outputs : VectorData CoherentNamed 4) (period : CoherentNamed × GeometricApproximation)
    (denominator : Division.Prepared comparison.first) :
    {sector : Metric.Sector form} → {occurrences : List (OwnerCorner owner)} →
      Corner target.sectors form sector occurrences → Type 1
  | sector, _, .original occurrence _ =>
      {_actual : Metric.Sector.Observation positive sector canonical comparison outputs period denominator //
        form = (inputs occurrence.face).form}
  | _, _, .cut corner _ _ before after =>
      Metric.Sector.Observation positive (Metric.Sector.ofCorner corner)
        canonical comparison outputs period denominator ×
      Observations positive canonical comparison outputs period denominator before ×
      Observations positive canonical comparison outputs period denominator after
  | _, _, .permute previous _ => Observations positive canonical comparison outputs period denominator previous

namespace Observations

variable {sector : Metric.Sector form} {occurrences : List (OwnerCorner owner)}

/-- Read the same complete original root-sector observation without evaluating its geometric lift again. -/
@[expose] def root : {sector : Metric.Sector form} → {occurrences : List (OwnerCorner owner)} →
    (tree : Corner target.sectors form sector occurrences) →
    Observations positive canonical comparison outputs period denominator tree →
      Metric.Sector.Observation positive sector canonical comparison outputs period denominator
  | _, _, .original _ _, actual => actual.val
  | _, _, .cut _ _ _ _ _, actual => actual.1
  | _, _, .permute previous _, actual => root previous actual

/-- Adopt an already completed original source-sector view at its actual inherited target leaf.

The target occurrence, matrix/ray isometry and exact inherited form remain
original indices. Only the supplied completed view and form evidence are
stored; no source or observation factory is called.
-/
def ofOriginal (occurrence : OwnerCorner owner)
    (chart : Metric.Sector.Isometry sector ((target.face occurrence.face).sector occurrence.position))
    (same : form = (inputs occurrence.face).form)
    (actual : Metric.Sector.Observation positive sector canonical comparison outputs period denominator) :
    Observations positive canonical comparison outputs period denominator (.original occurrence chart) :=
  ⟨actual, same⟩

/-- The original leaf adopter reads the same completed source-sector observation. -/
private theorem ofOriginal_root_proof (occurrence : OwnerCorner owner)
    (chart : Metric.Sector.Isometry sector ((target.face occurrence.face).sector occurrence.position))
    (same : form = (inputs occurrence.face).form)
    (actual : Metric.Sector.Observation positive sector canonical comparison outputs period denominator) :
    root (.original occurrence chart) (ofOriginal occurrence chart same actual) = actual := rfl

/-- The original leaf adopter reads the same retained source-sector view. -/
theorem ofOriginal_root (occurrence : OwnerCorner owner)
    (chart : Metric.Sector.Isometry sector ((target.face occurrence.face).sector occurrence.position))
    (same : form = (inputs occurrence.face).form)
    (actual : Metric.Sector.Observation positive sector canonical comparison outputs period denominator) :
    root (.original occurrence chart) (ofOriginal occurrence chart same actual) = actual :=
  ofOriginal_root_proof occurrence chart same actual

/-- Adopt one actual geometric cut together with its retained whole and both original child observation tuples. -/
def ofCut {base first last middle : Point Rational}
    (corner : Metric.Corner form base first last) (initial : Metric.Corner form base first middle)
    (terminal : Metric.Corner form base middle last)
    {before after : List (OwnerCorner owner)}
    (firstCut : Corner target.sectors form (Metric.Sector.ofCorner initial) before)
    (lastCut : Corner target.sectors form (Metric.Sector.ofCorner terminal) after)
    (whole : Metric.Sector.Observation positive (Metric.Sector.ofCorner corner)
      canonical comparison outputs period denominator)
    (initialCache : Observations positive canonical comparison outputs period denominator firstCut)
    (terminalCache : Observations positive canonical comparison outputs period denominator lastCut) :
    Observations positive canonical comparison outputs period denominator
      (.cut corner initial terminal firstCut lastCut) := ⟨whole, initialCache, terminalCache⟩

/-- The actual cut adopter reads its original complete whole-sector observation. -/
private theorem ofCut_root_proof {base first last middle : Point Rational}
    (corner : Metric.Corner form base first last) (initial : Metric.Corner form base first middle)
    (terminal : Metric.Corner form base middle last)
    {before after : List (OwnerCorner owner)}
    (firstCut : Corner target.sectors form (Metric.Sector.ofCorner initial) before)
    (lastCut : Corner target.sectors form (Metric.Sector.ofCorner terminal) after)
    (whole : Metric.Sector.Observation positive (Metric.Sector.ofCorner corner)
      canonical comparison outputs period denominator)
    (initialCache : Observations positive canonical comparison outputs period denominator firstCut)
    (terminalCache : Observations positive canonical comparison outputs period denominator lastCut) :
    root (.cut corner initial terminal firstCut lastCut)
      (ofCut corner initial terminal firstCut lastCut whole initialCache terminalCache) = whole := rfl

/-- Read the retained whole-sector view of the actual cut adopter. -/
theorem ofCut_root {base first last middle : Point Rational}
    (corner : Metric.Corner form base first last) (initial : Metric.Corner form base first middle)
    (terminal : Metric.Corner form base middle last)
    {before after : List (OwnerCorner owner)}
    (firstCut : Corner target.sectors form (Metric.Sector.ofCorner initial) before)
    (lastCut : Corner target.sectors form (Metric.Sector.ofCorner terminal) after)
    (whole : Metric.Sector.Observation positive (Metric.Sector.ofCorner corner)
      canonical comparison outputs period denominator)
    (initialCache : Observations positive canonical comparison outputs period denominator firstCut)
    (terminalCache : Observations positive canonical comparison outputs period denominator lastCut) :
    root (.cut corner initial terminal firstCut lastCut)
      (ofCut corner initial terminal firstCut lastCut whole initialCache terminalCache) = whole :=
  ofCut_root_proof corner initial terminal firstCut lastCut whole initialCache terminalCache

/-- Adopt an actual occurrence permutation while retaining the complete original observation tuple unchanged. -/
def ofPermutation {before after : List (OwnerCorner owner)}
    (tree : Corner target.sectors form sector before) (ordering : List.Perm before after)
    (actual : Observations positive canonical comparison outputs period denominator tree) :
    Observations positive canonical comparison outputs period denominator (.permute tree ordering) := actual

/-- Actual permutation adoption retains the entire original completed nested observation cache. -/
theorem ofPermutation_original {before after : List (OwnerCorner owner)}
    (tree : Corner target.sectors form sector before) (ordering : List.Perm before after)
    (actual : Observations positive canonical comparison outputs period denominator tree) :
    HEq (ofPermutation tree ordering actual) actual := HEq.rfl

/-- A genuine cut has more than one target occurrence and cannot satisfy a singleton fiber count. -/
private theorem cut_count_impossible {before after : List (OwnerCorner owner)}
    {base first last middle : Point Rational} (_corner : Metric.Corner form base first last)
    (initial : Metric.Corner form base first middle) (terminal : Metric.Corner form base middle last)
    (firstCut : Corner target.sectors form (Metric.Sector.ofCorner initial) before)
    (lastCut : Corner target.sectors form (Metric.Sector.ofCorner terminal) after)
    (count : (before ++ after).length = 1) : False := by
  have firstPositive := firstCut.occurrences_length_pos
  have lastPositive := lastCut.occurrences_length_pos
  rewrite [Append.length_append] at count
  have impossible (a b : Nat) (first : 0 < a) (last : 0 < b) (total : a + b = 1) : False := by omega0
  exact impossible _ _ firstPositive lastPositive count

/-- Adopt the actual root observation along a one-occurrence original tree without copying any chart or source. -/
private def singletonObservations :
    {sector : Metric.Sector form} → {occurrences : List (OwnerCorner owner)} →
    (tree : Corner target.sectors form sector occurrences) → occurrences.length = 1 →
    (∀ occurrence, occurrence ∈ occurrences → form = (inputs occurrence.face).form) →
    Metric.Sector.Observation positive sector canonical comparison outputs period denominator →
    Observations positive canonical comparison outputs period denominator tree
  | _, _, .original occurrence chart, _, forms, actual =>
      ofOriginal occurrence chart (forms occurrence (.head [])) actual
  | _, _, .cut corner initial terminal firstCut lastCut, count, _, _ =>
      False.elim (cut_count_impossible corner initial terminal firstCut lastCut count)
  | _, _, .permute previous order, count, forms, actual =>
      singletonObservations previous ((Permutation.length_eq order).trans count)
        (fun occurrence member => forms occurrence ((Permutation.mem_iff order occurrence).mp member)) actual

/-- The same actual root cache is retained by structural singleton adoption. -/
private theorem singletonObservations_root :
    {sector : Metric.Sector form} → {occurrences : List (OwnerCorner owner)} →
    (tree : Corner target.sectors form sector occurrences) → (count : occurrences.length = 1) →
    (forms : ∀ occurrence, occurrence ∈ occurrences → form = (inputs occurrence.face).form) →
    (actual : Metric.Sector.Observation positive sector canonical comparison outputs period denominator) →
    root tree (singletonObservations tree count forms actual) = actual
  | _, _, .original occurrence chart, _, forms, actual =>
      ofOriginal_root occurrence chart (forms occurrence (.head [])) actual
  | _, _, .cut corner initial terminal firstCut lastCut, count, _, _ =>
      False.elim (cut_count_impossible corner initial terminal firstCut lastCut count)
  | _, _, .permute previous order, count, forms, actual =>
      singletonObservations_root previous ((Permutation.length_eq order).trans count)
        (fun occurrence member => forms occurrence ((Permutation.mem_iff order occurrence).mp member)) actual

/-- Adopt a completed source observation on the same actual tree with a derived singleton target fiber.

The actual target occurrence supplies the genuine inherited Gram equation.
Nonempty cut children exclude a cut; original permutations retain their
original child and complete root cache. No chart, source or observer is
reconstructed and no desired source relation is a premise.
-/
def ofSingleton (tree : Corner target.sectors form sector occurrences) (occurrence : OwnerCorner owner)
    (singleton : occurrences = [occurrence]) (same : form = (inputs occurrence.face).form)
    (actual : Metric.Sector.Observation positive sector canonical comparison outputs period denominator) :
    Observations positive canonical comparison outputs period denominator tree :=
  singletonObservations tree (congrArg List.length singleton)
    (fun current member => by
      have retained : current ∈ [occurrence] := singleton ▸ member
      cases retained with
      | head => exact same
      | tail _ impossible => cases impossible) actual

/-- The exact singleton constructor retains its original complete root cache. -/
private theorem ofSingleton_root_proof (tree : Corner target.sectors form sector occurrences)
    (occurrence : OwnerCorner owner)
    (singleton : occurrences = [occurrence]) (same : form = (inputs occurrence.face).form)
    (actual : Metric.Sector.Observation positive sector canonical comparison outputs period denominator) :
    root tree (ofSingleton tree occurrence singleton same actual) = actual :=
  singletonObservations_root tree (congrArg List.length singleton)
    (fun current member => by
      have retained : current ∈ [occurrence] := singleton ▸ member
      cases retained with
      | head => exact same
      | tail _ impossible => cases impossible) actual

/-- Singleton adoption keeps the same complete source-sector observation, including its indexed paid quotient. -/
theorem ofSingleton_root (tree : Corner target.sectors form sector occurrences) (occurrence : OwnerCorner owner)
    (singleton : occurrences = [occurrence]) (same : form = (inputs occurrence.face).form)
    (actual : Metric.Sector.Observation positive sector canonical comparison outputs period denominator) :
    root tree (ofSingleton tree occurrence singleton same actual) = actual :=
  ofSingleton_root_proof tree occurrence singleton same actual

/-- An exact leaf view reads completed observations through each actual original target chart.

Only occurrences in the retained fiber are queried. The original target
row and its source/cache provenance supply these pullbacks; this function
view has no cut-node observations or proposed source-reading relations.
-/
abbrev LeafObservations (positive : form.Positive) (canonical : Diamond.Source form.determinant)
    {originalWord : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison originalWord canonical.word)
    (outputs : VectorData CoherentNamed 4) (period : CoherentNamed × GeometricApproximation)
    (denominator : Division.Prepared comparison.first) (occurrences : List (OwnerCorner owner)) :=
  ∀ (sector : Metric.Sector form) (occurrence : OwnerCorner owner), occurrence ∈ occurrences →
    Metric.Sector.Isometry sector ((target.face occurrence.face).sector occurrence.position) →
    Metric.Sector.Observation positive sector canonical comparison outputs period denominator

/-- Read an actual leaf root, or construct one genuinely missing internal cut-root observation.

Original permutations retain their child and the same leaf-view closure.
A cut computes its original cached-sector lift once and constructs just
that missing observation using the supplied source, quarter heads, whole
period and paid denominator. Existing leaf observations are only read.
-/
def rootOfLeaves (outputs_original : ∀ entry, outputs entry = (canonical.programs entry).output)
    (period_output : period.1 = comparison.last)
    (period_geometric : period.2 = RefinementProgram.geometricSum canonical.word) :
    {sector : Metric.Sector form} → {occurrences : List (OwnerCorner owner)} →
    (tree : Corner target.sectors form sector occurrences) →
    LeafObservations (target := target) positive canonical comparison outputs period denominator occurrences →
    Metric.Sector.Observation positive sector canonical comparison outputs period denominator
  | sector, _, .original occurrence chart, leaves => leaves sector occurrence (.head []) chart
  | _, _, .cut corner _ _ _ _, _ =>
      let sector := Metric.Sector.ofCorner corner
      let turn := sector.lifted positive
      let actual := canonical.observeTurn turn comparison outputs outputs_original
        period period_output period_geometric denominator
      Metric.Sector.Observation.ofTurn turn actual rfl
  | _, _, .permute previous order, leaves =>
      rootOfLeaves outputs_original period_output period_geometric previous
        (fun sector occurrence member chart =>
          leaves sector occurrence ((Permutation.mem_iff order occurrence).mp member) chart)

/-- Original leaf-root selection retains the same supplied completed observation and actual chart. -/
private theorem rootOfLeaves_original_proof
    (outputs_original : ∀ entry, outputs entry = (canonical.programs entry).output)
    (period_output : period.1 = comparison.last)
    (period_geometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (occurrence : OwnerCorner owner)
    (chart : Metric.Sector.Isometry sector ((target.face occurrence.face).sector occurrence.position))
    (leaves :
      LeafObservations (target := target) positive canonical comparison outputs period denominator [occurrence]) :
    rootOfLeaves outputs_original period_output period_geometric (.original occurrence chart) leaves =
      leaves sector occurrence (.head []) chart := rfl

/-- Selecting an original leaf root reads its exact existing completed source and quotient value. -/
theorem rootOfLeaves_original
    (outputs_original : ∀ entry, outputs entry = (canonical.programs entry).output)
    (period_output : period.1 = comparison.last)
    (period_geometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (occurrence : OwnerCorner owner)
    (chart : Metric.Sector.Isometry sector ((target.face occurrence.face).sector occurrence.position))
    (leaves :
      LeafObservations (target := target) positive canonical comparison outputs period denominator [occurrence]) :
    rootOfLeaves outputs_original period_output period_geometric (.original occurrence chart) leaves =
      leaves sector occurrence (.head []) chart :=
  rootOfLeaves_original_proof outputs_original period_output period_geometric occurrence chart leaves

/-- Complete the same original tree using supplied root and leaf observations and genuine inherited face forms.

Each needed child-leaf root is read once from its actual chart view. A cut
materializes each child root and completed tuple once; the supplied root is kept
unchanged. Only missing internal child roots are observed, using the same
retained source/program/head/period/paid-denominator caches. The form law
is local to actual fiber members and imposes no surface CommonParameter.
-/
def ofLeaves (outputs_original : ∀ entry, outputs entry = (canonical.programs entry).output)
    (period_output : period.1 = comparison.last)
    (period_geometric : period.2 = RefinementProgram.geometricSum canonical.word) :
    {sector : Metric.Sector form} → {occurrences : List (OwnerCorner owner)} →
    (tree : Corner target.sectors form sector occurrences) →
    (∀ occurrence, occurrence ∈ occurrences → form = (inputs occurrence.face).form) →
    LeafObservations (target := target) positive canonical comparison outputs period denominator occurrences →
    Metric.Sector.Observation positive sector canonical comparison outputs period denominator →
    Observations positive canonical comparison outputs period denominator tree
  | _, _, .original occurrence chart, forms, _, actual =>
      ofOriginal occurrence chart (forms occurrence (.head [])) actual
  | _, _, .cut corner initial terminal before after, forms, leaves, actual =>
      let initialLeaves :
        LeafObservations (target := target) positive canonical comparison outputs period denominator _ :=
        fun sector occurrence member chart =>
          leaves sector occurrence (Membership.mem_append.mpr (Or.inl member)) chart
      let terminalLeaves :
        LeafObservations (target := target) positive canonical comparison outputs period denominator _ :=
        fun sector occurrence member chart =>
          leaves sector occurrence (Membership.mem_append.mpr (Or.inr member)) chart
      let firstRoot := rootOfLeaves outputs_original period_output period_geometric before initialLeaves
      let lastRoot := rootOfLeaves outputs_original period_output period_geometric after terminalLeaves
      let first := ofLeaves outputs_original period_output period_geometric before
        (fun occurrence member => forms occurrence (Membership.mem_append.mpr (Or.inl member)))
        initialLeaves firstRoot
      let last := ofLeaves outputs_original period_output period_geometric after
        (fun occurrence member => forms occurrence (Membership.mem_append.mpr (Or.inr member)))
        terminalLeaves lastRoot
      ofCut corner initial terminal before after actual first last
  | _, _, .permute previous order, forms, leaves, actual =>
      ofLeaves outputs_original period_output period_geometric previous
        (fun occurrence member => forms occurrence ((Permutation.mem_iff order occurrence).mp member))
        (fun sector occurrence member chart =>
          leaves sector occurrence ((Permutation.mem_iff order occurrence).mp member) chart) actual

/-- The complete original root cache is retained by structural tree completion. -/
private theorem ofLeaves_root_proof
    (outputs_original : ∀ entry, outputs entry = (canonical.programs entry).output)
    (period_output : period.1 = comparison.last)
    (period_geometric : period.2 = RefinementProgram.geometricSum canonical.word) :
    {sector : Metric.Sector form} → {occurrences : List (OwnerCorner owner)} →
    (tree : Corner target.sectors form sector occurrences) →
    (forms : ∀ occurrence, occurrence ∈ occurrences → form = (inputs occurrence.face).form) →
    (leaves :
      LeafObservations (target := target) positive canonical comparison outputs period denominator occurrences) →
    (actual : Metric.Sector.Observation positive sector canonical comparison outputs period denominator) →
    root tree (ofLeaves outputs_original period_output period_geometric tree forms leaves actual) = actual
  | _, _, .original _ _, _, _, _ => rfl
  | _, _, .cut _ _ _ _ _, _, _, _ => rfl
  | _, _, .permute previous order, forms, leaves, actual =>
      ofLeaves_root_proof outputs_original period_output period_geometric previous
        (fun occurrence member => forms occurrence ((Permutation.mem_iff order occurrence).mp member))
        (fun sector occurrence member chart =>
          leaves sector occurrence ((Permutation.mem_iff order occurrence).mp member) chart) actual

/-- Full tree completion retains the exact supplied root observation, including its original completed quotient. -/
theorem ofLeaves_root
    (outputs_original : ∀ entry, outputs entry = (canonical.programs entry).output)
    (period_output : period.1 = comparison.last)
    (period_geometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (tree : Corner target.sectors form sector occurrences)
    (forms : ∀ occurrence, occurrence ∈ occurrences → form = (inputs occurrence.face).form)
    (leaves : LeafObservations (target := target) positive canonical comparison outputs period denominator occurrences)
    (actual : Metric.Sector.Observation positive sector canonical comparison outputs period denominator) :
    root tree (ofLeaves outputs_original period_output period_geometric tree forms leaves actual) = actual :=
  ofLeaves_root_proof outputs_original period_output period_geometric tree forms leaves actual

/-- Every original target corner retains its own completed source and paid-period observation. -/
abbrev TargetBank
    (sources : ∀ face : Fin faceCount, Diamond.Source (inputs face).form.determinant)
    (words : Fin faceCount → List RefinementProgram)
    (comparisons : ∀ face, RefinementProgram.OutputSumComparison (words face) (sources face).word)
    (heads : Fin faceCount → VectorData CoherentNamed 4)
    (periods : Fin faceCount → CoherentNamed × GeometricApproximation)
    (denominators : ∀ face, Division.Prepared (comparisons face).first) :=
  DependentVector fun face : Fin faceCount => DependentVector fun position : Fin 3 =>
    Metric.Sector.Observation (target.face face).positive ((target.face face).sector position)
      (sources face) (comparisons face) (heads face) (periods face) (denominators face)

namespace TargetBank

variable {sources : ∀ face : Fin faceCount, Diamond.Source (inputs face).form.determinant}
  {words : Fin faceCount → List RefinementProgram}
  {comparisons : ∀ face, RefinementProgram.OutputSumComparison (words face) (sources face).word}
  {heads : Fin faceCount → VectorData CoherentNamed 4}
  {periods : Fin faceCount → CoherentNamed × GeometricApproximation}
  {denominators : ∀ face, Division.Prepared (comparisons face).first}

/-- Read the same completed normalized source head at its original bounded target occurrence. -/
abbrev reading (bank : TargetBank (target := target) sources words comparisons heads periods denominators)
    (occurrence : OwnerCorner owner) : CoherentNamed :=
  ((bank.get occurrence.face).get occurrence.position).source.reading

end TargetBank

set_option genInjectivity false in
/-- Retain the actual binary source fold and its synchronized geometric view.

The first comparison derives the root reading from original chart/cut
geometry. The second realizes this actual binary fold by the retained
geometric fold. Its finite sample equation uses the displayed target fiber,
including every occurrence and its original permutation multiplicity.
-/
structure Interpretation (views : OwnerCorner owner → GeometricApproximation)
    (occurrences : List (OwnerCorner owner)) (reading : CoherentNamed) where
  /-- The actual binary folded source reading. -/
  value : CoherentNamed
  /-- The synchronized binary folded geometric approximation view. -/
  geometric : GeometricApproximation
  /-- The derived comparison between the root source reading and this binary fold. -/
  relation : NamedEquivalent reading.name value.name
  /-- The comparison realizing the binary fold by its retained geometric view. -/
  toView : NamedEquivalent value.name geometric.toApproximation.toNamed
  /-- Every finite sample of the retained geometric fold sums the displayed target fiber views. -/
  sample_eq : ∀ stage, geometric.sample stage =
    Norm.Sum.Basic.gaussianSum (occurrences.map fun occurrence => (views occurrence).sample stage)

/-- Construct the actual binary fold and geometric view through one original tree traversal.

Each original target observation and selected view is read once at a leaf.
Both actual child caches are retained at a cut; the same geometric split
establishes the root comparison. A permutation transports scalar samples
only and leaves all original productive/geometric caches unchanged.
-/
private def interpretWithViews
    (sources : ∀ face : Fin faceCount, Diamond.Source (inputs face).form.determinant)
    (words : Fin faceCount → List RefinementProgram)
    (comparisons : ∀ face, RefinementProgram.OutputSumComparison (words face) (sources face).word)
    (heads : Fin faceCount → VectorData CoherentNamed 4)
    (periods : Fin faceCount → CoherentNamed × GeometricApproximation)
    (denominators : ∀ face, Division.Prepared (comparisons face).first)
    (bank : TargetBank (target := target) sources words comparisons heads periods denominators)
    (diagonalForm : Gram Rational) (diagonal : diagonalForm.matrix = ⟨1, 0, 0, form.determinant⟩)
    (quarters : DependentVector fun entry : Fin 4 =>
      Path.Winding.Comparison (canonical.preparations.get entry).edge form.determinant)
    (periodProgram : CertifiedProgram.Program Diamond.Source.periodOperations)
    (period_original : periodProgram = canonical.periodProgram)
    (selectView : OwnerCorner owner → CoherentNamed → GeometricApproximation)
    (viewOriginal : ∀ occurrence, selectView occurrence (TargetBank.reading bank occurrence) =
      GeometricApproximation.ofNamed (TargetBank.reading bank occurrence).name) :
    {sector : Metric.Sector form} → {occurrences : List (OwnerCorner owner)} →
    (tree : Corner target.sectors form sector occurrences) →
    (actual : Observations positive canonical comparison outputs period denominator tree) →
    Interpretation (fun occurrence => selectView occurrence (TargetBank.reading bank occurrence))
      occurrences (root tree actual).source.reading
  | _, _, .original occurrence chart, actual =>
      let terminal := (bank.get occurrence.face).get occurrence.position
      let head := terminal.source.reading
      let view := selectView occurrence head
      let relation := Metric.Sector.Observation.isometry_reading chart actual.property actual.val terminal
      let toView := Additive.Sum.headEquivalent head view (viewOriginal occurrence)
      ⟨head, view, relation, toView, fun stage => by
        change view.sample stage = view.sample stage + 0
        exact (Basic.add_zero (view.sample stage)).symm⟩
  | _, _, .cut corner initial terminal before after, actual =>
      let first := interpretWithViews sources words comparisons heads periods denominators bank
        diagonalForm diagonal quarters periodProgram period_original selectView viewOriginal before actual.2.1
      let last := interpretWithViews sources words comparisons heads periods denominators bank
        diagonalForm diagonal quarters periodProgram period_original selectView viewOriginal after actual.2.2
      let addition := Metric.Sector.Observation.cut_reading corner initial terminal
        (root before actual.2.1) (root after actual.2.2) actual.1
        diagonalForm diagonal quarters periodProgram period_original
      let fold := CoherentNamed.add first.value last.value
      let view := first.geometric.add last.geometric
      let relation := addition.symm.trans (coherentAdd_respects
        (root before actual.2.1).source.reading first.value
        (root after actual.2.2).source.reading last.value first.relation last.relation)
      let toView := Comparison.coherentAdd_equivalent_geometricAdd first.value last.value
        first.geometric last.geometric first.toView last.toView
      ⟨fold, view, relation, toView, fun stage => by
        change first.geometric.sample stage + last.geometric.sample stage = _
        rewrite [Map.map_append, Norm.Sum.Basic.gaussianSum_append]
        exact congrArg₂ (fun first last : Canonical => first + last)
          (first.sample_eq stage) (last.sample_eq stage)⟩
  | _, _, .permute previous ordering, actual =>
      let retained := interpretWithViews sources words comparisons heads periods denominators bank
        diagonalForm diagonal quarters periodProgram period_original selectView viewOriginal previous actual
      ⟨retained.value, retained.geometric, retained.relation, retained.toView, fun stage =>
        (retained.sample_eq stage).trans
          (Norm.Sum.Basic.gaussianSum_map_perm
            (fun occurrence => (selectView occurrence (TargetBank.reading bank occurrence)).sample stage)
            ordering)⟩

/-- Interpret an original inherited tree while adopting the same supplied target sampling-view bank.

The root, target observations, source programs, heads, period and paid
quotient remain original operands. Both actual child productive/geometric
folds are constructed once; original isometries and cuts derive their source
comparison without a supplied reading or scanner equation.
-/
def interpretation
    (sources : ∀ face : Fin faceCount, Diamond.Source (inputs face).form.determinant)
    (words : Fin faceCount → List RefinementProgram)
    (comparisons : ∀ face, RefinementProgram.OutputSumComparison (words face) (sources face).word)
    (heads : Fin faceCount → VectorData CoherentNamed 4)
    (periods : Fin faceCount → CoherentNamed × GeometricApproximation)
    (denominators : ∀ face, Division.Prepared (comparisons face).first)
    (bank : TargetBank (target := target) sources words comparisons heads periods denominators)
    (diagonalForm : Gram Rational) (diagonal : diagonalForm.matrix = ⟨1, 0, 0, form.determinant⟩)
    (quarters : DependentVector fun entry : Fin 4 =>
      Path.Winding.Comparison (canonical.preparations.get entry).edge form.determinant)
    (periodProgram : CertifiedProgram.Program Diamond.Source.periodOperations)
    (period_original : periodProgram = canonical.periodProgram)
    (views : OwnerCorner owner → GeometricApproximation)
    (viewOriginal : ∀ occurrence, views occurrence =
      GeometricApproximation.ofNamed (TargetBank.reading bank occurrence).name)
    {sector : Metric.Sector form} {occurrences : List (OwnerCorner owner)}
    (tree : Corner target.sectors form sector occurrences)
    (actual : Observations positive canonical comparison outputs period denominator tree) :
    Interpretation views occurrences (root tree actual).source.reading :=
  interpretWithViews sources words comparisons heads periods denominators bank
    diagonalForm diagonal quarters periodProgram period_original (fun occurrence _ => views occurrence)
    viewOriginal tree actual

/-- Interpret an original inherited tree and retain its original productive cut fold and source comparison.

The shared traversal also retains the synchronized geometric fold needed
for independent ordered-fiber comparison. This computing entry point creates
only its missing canonical head sampling views, with no source/program or
paid-observation replay; the existing result contract is unchanged.
-/
def interpret
    (sources : ∀ face : Fin faceCount, Diamond.Source (inputs face).form.determinant)
    (words : Fin faceCount → List RefinementProgram)
    (comparisons : ∀ face, RefinementProgram.OutputSumComparison (words face) (sources face).word)
    (heads : Fin faceCount → VectorData CoherentNamed 4)
    (periods : Fin faceCount → CoherentNamed × GeometricApproximation)
    (denominators : ∀ face, Division.Prepared (comparisons face).first)
    (bank : TargetBank (target := target) sources words comparisons heads periods denominators)
    (diagonalForm : Gram Rational) (diagonal : diagonalForm.matrix = ⟨1, 0, 0, form.determinant⟩)
    (quarters : DependentVector fun entry : Fin 4 =>
      Path.Winding.Comparison (canonical.preparations.get entry).edge form.determinant)
    (periodProgram : CertifiedProgram.Program Diamond.Source.periodOperations)
    (period_original : periodProgram = canonical.periodProgram)
    {sector : Metric.Sector form} {occurrences : List (OwnerCorner owner)}
    (tree : Corner target.sectors form sector occurrences)
    (actual : Observations positive canonical comparison outputs period denominator tree) :
    (fold : CoherentNamed) × NamedEquivalent (root tree actual).source.reading.name fold.name :=
  let retained := interpretWithViews sources words comparisons heads periods denominators bank
    diagonalForm diagonal quarters periodProgram period_original
    (fun _ head => GeometricApproximation.ofNamed head.name) (fun _ => rfl) tree actual
  ⟨retained.value, retained.relation⟩

namespace Interpretation

variable {views : OwnerCorner owner → GeometricApproximation} {occurrences : List (OwnerCorner owner)}
  {reading : CoherentNamed}

/-- Compare the same retained binary interpretation with independently supplied ordered target folds.

The actual target heads and their canonical views give both whole-fold
provenance equations. Original finite samples identify the cached binary
geometric fold with that displayed order; the existing supplied-observation
adopter reads both whole target objects. No source, turn, count or output
relation is assumed, and neither the tree nor its source bank is replayed.
-/
def ordered (actual : Interpretation views occurrences reading)
    (heads : OwnerCorner owner → CoherentNamed)
    (viewOriginal : ∀ occurrence, views occurrence = GeometricApproximation.ofNamed (heads occurrence).name)
    (value : CoherentNamed) (geometric : GeometricApproximation)
    (valueOriginal : value = Additive.Sum.sumList (occurrences.map heads))
    (geometricOriginal : geometric = Additive.Sum.geometricList (occurrences.map views)) :
    NamedEquivalent reading.name value.name :=
  let after := Additive.Sum.equivalent_geometric_ofObservations heads views viewOriginal occurrences
    value geometric valueOriginal geometricOriginal
  have sample (stage : Nat) : geometric.sample stage =
      Norm.Sum.Basic.gaussianSum (occurrences.map fun occurrence => (views occurrence).sample stage) := by
    have retained := Additive.Sum.geometricList_sample (occurrences.map views) stage
    have flattened := Map.map_map (fun view : GeometricApproximation => view.sample stage) views occurrences
    exact (congrArg (fun candidate : GeometricApproximation => candidate.sample stage) geometricOriginal).trans
      (retained.trans (congrArg Norm.Sum.Basic.gaussianSum flattened))
  let middle := Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq actual.geometric.toApproximation geometric.toApproximation
      (fun stage => (actual.sample_eq stage).trans (sample stage).symm))
  actual.relation.trans (actual.toView.trans (middle.trans after.symm))

end Interpretation

end Observations

end Purelib.Geometry.Surfaces.Triangulation.Refinement.Corner
