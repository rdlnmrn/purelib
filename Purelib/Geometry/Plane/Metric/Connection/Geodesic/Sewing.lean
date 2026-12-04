module

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation

public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing
public import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source.Bank
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Data.List.OfFn.Basic

/-!
# Common-frame curvature, geodesic and corner source assembly

The original local rational-box constructors provide their retained area
and side comparisons. Actual opposite physical sides and the original
occurrence permutation derive Stokes sewing. Independent geodesic source
admissions provide the ordinary-plus-connection comparison. Operational
arithmetic cancels the negative-curvature area against the connection word,
leaving the ordinary tangent and corner word. No period or Euler reading
is assumed here; those require their own original geometric/source proof.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Topology.Mesh.IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Topology.Surface.Triangulation (Gluing Incidence)
open Purelib.Topology.Polygon
open Purelib.Data.List
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

/-- Actual signed area and connection observations cancel, retaining both supplied output objects. -/
private def cancel (area positive boundary : CoherentNamed)
    (positive_eq : positive = CoherentNamed.neg area)
    (stokes : Equivalence.NamedEquivalent area.name boundary.name) :
    Equivalence.NamedEquivalent (CoherentNamed.add positive boundary).name (CoherentNamed.Coherence.exact 0).name :=
  let original := Eq.ndrec
    (motive := fun output => Equivalence.NamedEquivalent positive.name output.name)
    (Equivalence.NamedEquivalent.refl positive.name) positive_eq
  (Congruence.coherentAdd_respects positive (CoherentNamed.neg area) boundary area original stokes.symm).trans
    (Arithmetic.Neg.coherentAdd_neg_left area)

/-- Sew the actual common-frame sources while retaining the full ordinary tangent word.

The local bank is the original rational-box source-comparison bank produced
from genuine reciprocal bounds, polynomial Green models and independent side
admissions. The boundary addition is the original ordered source result
derived by `Source.sum` from genuine geodesic/ordinary/connection admissions.
Opposite physical curves and their retained differentials justify internal
cancellation. The supplied positive-curvature and whole source/target
observations are adopted unchanged; no global balance, period or count is input.
-/
def assemble {vertexCount count : Nat} (cells : VectorData (IndexedQuadrilateral vertexCount) count)
    {areas : VectorData CachedProgram count} {programs : VectorData (VectorData RefinementProgram 4) count}
    {locals : Family.SourceComparison.Bank areas programs} {indices : List (Fin count)}
    (retained : Family.SourceComparison.SumComparison locals indices)
    (forms : VectorData (RationalFunction 2) 2) (curves : VectorData (VectorData RationalCurve 4) count)
    (differentials : Family.SourceComparison.Differentials curves)
    (admitted : ∀ cell side, ((programs.get cell).get side).Admits
      (RationalForm.coefficient forms ((curves.get cell).get side) ((differentials.get cell).get side)))
    (observations : VectorData (VectorData CoherentNamed 4) count)
    (observation_eq : ∀ cell side, (observations.get cell).get side = ((programs.get cell).get side).output)
    (outer : List (Fin count × Fin 4)) (pairs : List ((Fin count × Fin 4) × (Fin count × Fin 4)))
    (incidence : List.Perm (Family.SourceComparison.occurrences cells indices)
      (outer ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (opposite : ∀ pair ∈ pairs, Family.SourceComparison.Opposite cells curves differentials pair)
    {geodesicPrograms ordinaryPrograms : (Fin count × Fin 4) → RefinementProgram}
    (boundary : RefinementProgram.OutputSumAddition geodesicPrograms ordinaryPrograms
      (Family.SourceComparison.occurrenceProgram programs) outer)
    (positive corners source target : CoherentNamed) (positive_eq : positive = CoherentNamed.neg retained.area)
    (source_eq : source = CoherentNamed.add (CoherentNamed.add positive boundary.first) corners)
    (target_eq : target = CoherentNamed.add boundary.second corners) :
    Equivalence.NamedEquivalent source.name target.name := by
  let connection := boundary.third
  have stokes := Family.SourceComparison.sewn cells retained forms curves differentials admitted
    observations observation_eq outer pairs incidence opposite connection boundary.third_eq
  let zero := CoherentNamed.Coherence.exact 0
  have cancelConnection := cancel retained.area positive connection positive_eq stokes
  have rearrange := (Congruence.coherentAdd_respects positive positive boundary.first
    (CoherentNamed.add boundary.second connection) (Equivalence.NamedEquivalent.refl positive.name)
    boundary.equivalent).trans
      ((Congruence.coherentAdd_respects positive positive (CoherentNamed.add boundary.second connection)
        (CoherentNamed.add connection boundary.second) (Equivalence.NamedEquivalent.refl positive.name)
        (Arithmetic.Add.coherentAdd_comm boundary.second connection)).trans
          ((Arithmetic.Add.coherentAdd_assoc positive connection boundary.second).symm.trans
            ((Congruence.coherentAdd_respects (CoherentNamed.add positive connection) zero boundary.second
              boundary.second cancelConnection (Equivalence.NamedEquivalent.refl _)).trans
                (Arithmetic.Add.coherentAdd_zero_left boundary.second))))
  let beginning := Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent source.name output.name)
    (Equivalence.NamedEquivalent.refl source.name) source_eq
  let ending := Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent output.name target.name)
    (Equivalence.NamedEquivalent.refl target.name) target_eq
  exact beginning.trans ((Congruence.coherentAdd_respects (CoherentNamed.add positive boundary.first)
    boundary.second corners corners rearrange (Equivalence.NamedEquivalent.refl corners.name)).trans ending)

/-- Cancel actual chart curvature against the common boundary while retaining both frame-charge words.

The same supplied area, physical boundary and ordinary observations keep
both signed frame correction folds. Their completed paid comparisons and
the actual positive-area negation derive the result by finite operational
cancellation; no correction is discarded or identified with a period.
-/
def frame_cancel (area positive geodesic ordinary common inner outer corners : CoherentNamed)
    (positive_eq : positive = CoherentNamed.neg area)
    (stokes : Equivalence.NamedEquivalent area.name (CoherentNamed.add common inner).name)
    (boundary : Equivalence.NamedEquivalent geodesic.name
      (CoherentNamed.add ordinary (CoherentNamed.add common outer)).name) :
    Equivalence.NamedEquivalent (CoherentNamed.add (CoherentNamed.add positive geodesic) corners).name
      (CoherentNamed.add (CoherentNamed.add ordinary corners)
        (CoherentNamed.add outer (CoherentNamed.neg inner))).name := by
  let negativeCommon := CoherentNamed.neg common
  let negativeInner := CoherentNamed.neg inner
  let ordinaryOuter := CoherentNamed.add ordinary outer
  let zero := CoherentNamed.Coherence.exact 0
  have positiveOriginal := Eq.ndrec
    (motive := fun output => Equivalence.NamedEquivalent positive.name output.name)
    (Equivalence.NamedEquivalent.refl positive.name) positive_eq
  have negative := positiveOriginal.trans
    ((Coherent.Additive.coherentNeg_respects area (CoherentNamed.add common inner) stokes).trans
      (Coherent.Additive.coherentNeg_add common inner).symm)
  have geodesicOriginal := boundary.trans
    ((Coherent.Additive.coherentAdd_swap_assoc ordinary common outer).trans
      (Arithmetic.Add.coherentAdd_assoc common ordinary outer))
  have paired := (Congruence.coherentAdd_respects positive (CoherentNamed.add negativeCommon negativeInner)
    geodesic (CoherentNamed.add common ordinaryOuter) negative geodesicOriginal).trans
      (Coherent.Additive.coherentAdd_interchange negativeCommon negativeInner common ordinaryOuter)
  have cancellation := paired.trans
    ((Congruence.coherentAdd_respects (CoherentNamed.add negativeCommon common) zero
      (CoherentNamed.add negativeInner ordinaryOuter) (CoherentNamed.add negativeInner ordinaryOuter)
      (Arithmetic.Neg.coherentAdd_neg_left common) (Equivalence.NamedEquivalent.refl _)).trans
        (Arithmetic.Add.coherentAdd_zero_left (CoherentNamed.add negativeInner ordinaryOuter)))
  have charge := cancellation.trans
    ((Coherent.Additive.coherentAdd_swap_assoc negativeInner ordinary outer).trans
      ((Arithmetic.Add.coherentAdd_assoc ordinary negativeInner outer).trans
        (Congruence.coherentAdd_respects ordinary ordinary (CoherentNamed.add negativeInner outer)
          (CoherentNamed.add outer negativeInner) (Equivalence.NamedEquivalent.refl _)
          (Arithmetic.Add.coherentAdd_comm negativeInner outer))))
  exact (Congruence.coherentAdd_respects (CoherentNamed.add positive geodesic)
    (CoherentNamed.add ordinary (CoherentNamed.add outer negativeInner)) corners corners charge
    (Equivalence.NamedEquivalent.refl _)).trans
      ((Arithmetic.Add.coherentAdd_assoc ordinary (CoherentNamed.add outer negativeInner) corners).trans
        ((Congruence.coherentAdd_respects ordinary ordinary
          (CoherentNamed.add (CoherentNamed.add outer negativeInner) corners)
          (CoherentNamed.add corners (CoherentNamed.add outer negativeInner)) (Equivalence.NamedEquivalent.refl _)
          (Arithmetic.Add.coherentAdd_comm (CoherentNamed.add outer negativeInner) corners)).trans
            (Arithmetic.Add.coherentAdd_assoc ordinary corners (CoherentNamed.add outer negativeInner)).symm))

/-- Assemble finite chart sources with their actual signed frame-charge inventory.

The local rational-box comparisons and original side-occurrence permutation
supply curvature sewing. Both retained frame-source additions are obtained
from genuine local form admissions, for example by `FrameChange.Source.Bank.addition`.
The common physical sides cancel only through their independent admissions
and actual reverse positions and tangents. The resulting charge is the outer
angular word minus the full angular inventory; inverse frame and reversed
traversal are not assigned cancelling signs. Ordinary tangent and corner
sources remain explicit, with no period, Euler or global balance premise.
-/
def assemble_frame {vertexCount count : Nat} (cells : VectorData (IndexedQuadrilateral vertexCount) count)
    {areas : VectorData CachedProgram count} {programs : VectorData (VectorData RefinementProgram 4) count}
    {locals : Family.SourceComparison.Bank areas programs} {indices : List (Fin count)}
    (retained : Family.SourceComparison.SumComparison locals indices)
    (commonForms : (Fin count × Fin 4) → VectorData (RationalFunction 2) 2)
    (commonCurves : (Fin count × Fin 4) → RationalCurve)
    (commonDifferentials : ∀ occurrence, (commonCurves occurrence).Differential)
    (_commonDefined : ∀ occurrence time, 0 ≤ time → time ≤ 1 →
      (commonCurves occurrence).denominatorAt time ≠ 0)
    {commonPrograms angularPrograms : (Fin count × Fin 4) → RefinementProgram}
    (commonAdmitted : ∀ occurrence, (commonPrograms occurrence).Admits
      (RationalForm.coefficient (commonForms occurrence) (commonCurves occurrence)
        (commonDifferentials occurrence)))
    (commonObservations : (Fin count × Fin 4) → CoherentNamed)
    (commonOriginal : ∀ occurrence, commonObservations occurrence = (commonPrograms occurrence).output)
    (outer : List (Fin count × Fin 4)) (pairs : List ((Fin count × Fin 4) × (Fin count × Fin 4)))
    (incidence : List.Perm (Family.SourceComparison.occurrences cells indices)
      (outer ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (opposite : ∀ pair ∈ pairs,
      (cells.get pair.2.1).boundaryEdge pair.2.2 = ((cells.get pair.1.1).boundaryEdge pair.1.2).reverse ∧
        Scaled.FrameChange.Source.Opposite commonForms commonCurves commonDifferentials pair.1 pair.2)
    (fullFrame : RefinementProgram.OutputSumAddition (Family.SourceComparison.occurrenceProgram programs)
      commonPrograms angularPrograms (Family.SourceComparison.occurrences cells indices))
    (outerFrame : RefinementProgram.OutputSumAddition (Family.SourceComparison.occurrenceProgram programs)
      commonPrograms angularPrograms outer)
    {geodesicPrograms ordinaryPrograms : (Fin count × Fin 4) → RefinementProgram}
    (boundary : RefinementProgram.OutputSumAddition geodesicPrograms ordinaryPrograms
      (Family.SourceComparison.occurrenceProgram programs) outer)
    (positive corners source target : CoherentNamed) (positive_eq : positive = CoherentNamed.neg retained.area)
    (source_eq : source = CoherentNamed.add (CoherentNamed.add positive boundary.first) corners)
    (target_eq : target = CoherentNamed.add (CoherentNamed.add boundary.second corners)
      (CoherentNamed.add outerFrame.third (CoherentNamed.neg fullFrame.third))) :
    Equivalence.NamedEquivalent source.name target.name := by
  have sameInventory : retained.sides = fullFrame.first :=
    (retained.sides_eq.trans (congrArg RefinementProgram.outputSum
      (Family.SourceComparison.occurrences_programs cells programs indices)).symm).trans
        fullFrame.first_eq.symm
  have adoptedInventory := Eq.ndrec
    (motive := fun output => Equivalence.NamedEquivalent retained.sides.name output.name)
    (Equivalence.NamedEquivalent.refl retained.sides.name) sameInventory
  have sewn := Scaled.FrameChange.Source.sewn_ofBank
    (source := Family.SourceComparison.occurrenceProgram programs)
    (common := commonPrograms) (correction := angularPrograms) (commonForms := commonForms)
    (commonCurves := commonCurves) (commonDifferentials := commonDifferentials)
    (commonAdmission := commonAdmitted) (commonOutputs := commonObservations) (common_eq := commonOriginal)
    (Family.SourceComparison.occurrences cells indices) outer pairs fullFrame incidence
    (fun pair member => (opposite pair member).2) outerFrame.second outerFrame.second_eq
  have stokes := retained.comparison.trans (adoptedInventory.trans sewn)
  have sameOuter : boundary.third = outerFrame.first :=
    boundary.third_eq.trans outerFrame.first_eq.symm
  have adoptedOuter := Eq.ndrec
    (motive := fun output => Equivalence.NamedEquivalent boundary.third.name output.name)
    (Equivalence.NamedEquivalent.refl boundary.third.name) sameOuter
  have geodesic := boundary.equivalent.trans
    (Congruence.coherentAdd_respects boundary.second boundary.second boundary.third
      (CoherentNamed.add outerFrame.second outerFrame.third) (Equivalence.NamedEquivalent.refl _)
      (adoptedOuter.trans outerFrame.equivalent))
  have assembled := frame_cancel retained.area positive boundary.first boundary.second outerFrame.second
    fullFrame.third outerFrame.third corners positive_eq stokes geodesic
  let beginning := Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent source.name output.name)
    (Equivalence.NamedEquivalent.refl source.name) source_eq
  let ending := Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent output.name target.name)
    (Equivalence.NamedEquivalent.refl target.name) target_eq
  exact beginning.trans (assembled.trans ending)

open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Data.Gaussian.Basic (Canonical)

/-- Replace the original assembled frame charge by its actual signed phase reading.

The supplied geometric comparison is the original assembly of curvature,
boundary and corners. The two frame folds have their original paired-source
charge and the phase whole has its own endpoint reading. Negation keeps
both chronological anchors, reverses the signed phase count, and preserves
the original unpaired angular contribution.
-/
def frame_reading_ofPhase (source ordinaryAndCorners exterior full unpaired phase first last period : CoherentNamed)
    (count : Int)
    (assembled : Equivalence.NamedEquivalent source.name
      (CoherentNamed.add ordinaryAndCorners (CoherentNamed.add exterior (CoherentNamed.neg full))).name)
    (paired : Equivalence.NamedEquivalent (CoherentNamed.add exterior (CoherentNamed.neg full)).name
      (CoherentNamed.neg (CoherentNamed.add unpaired phase)).name)
    (reading : Endpoint.Reading phase first last period count) :
    Equivalence.NamedEquivalent source.name
      (CoherentNamed.add ordinaryAndCorners (CoherentNamed.add (CoherentNamed.neg unpaired)
        (CoherentNamed.add (Coherent.Additive.subtractName (CoherentNamed.neg last) (CoherentNamed.neg first))
          (CoherentNamed.mul (CoherentNamed.Coherence.exact ((-count : Int) : Canonical)) period)))).name := by
  let negative := Endpoint.Reading.negate phase first last period count reading
  let charge := paired.trans ((Coherent.Additive.coherentNeg_add unpaired phase).symm.trans
    (Congruence.coherentAdd_respects (CoherentNamed.neg unpaired) (CoherentNamed.neg unpaired) _ _
      (Equivalence.NamedEquivalent.refl _) negative))
  exact assembled.trans (Congruence.coherentAdd_respects ordinaryAndCorners ordinaryAndCorners _ _
    (Equivalence.NamedEquivalent.refl _) charge)

/-- Assemble radial chart sources while preserving the full angular correction on collapsed physical sides.

Checked triangle incidence determines the active exterior, internal reverse
pairs and separate fourth-side occurrences. Actual stationary physical
tangents and the same admitted common-source heads derive the collapsed
zero comparison. Only this common physical fold is removed: the full and
exterior angular folds remain the supplied original values, including any
nonzero collapsed coordinate correction. No ordinary tangent admission is
required on a stationary side, and Euler charge remains independent.
-/
def assemble_frame_radial {vertexCount count : Nat}
    {owner : Stokes.Triangulation vertexCount count} {gluing : Gluing owner}
    (checked : Incidence gluing) (cells : VectorData (IndexedQuadrilateral vertexCount) count)
    (_cellsOriginal : ∀ face, cells.get face = IndexedQuadrilateral.ofTriangle (owner.faces face))
    (faces : List (Fin count)) (facesOriginal : faces = List.ofFn fun face : Fin count => face)
    {areas : VectorData CachedProgram count} {programs : VectorData (VectorData RefinementProgram 4) count}
    {locals : Family.SourceComparison.Bank areas programs}
    (retained : Family.SourceComparison.SumComparison locals faces)
    (commonForms : (Fin count × Fin 4) → VectorData (RationalFunction 2) 2)
    (commonCurves : VectorData (VectorData RationalCurve 4) count)
    (commonDifferentials : Family.SourceComparison.Differentials commonCurves)
    {commonPrograms : VectorData (VectorData RefinementProgram 4) count}
    {angularPrograms : (Fin count × Fin 4) → RefinementProgram}
    (commonAdmitted : ∀ face side, ((commonPrograms.get face).get side).Admits
      (RationalForm.coefficient (commonForms (face, side)) ((commonCurves.get face).get side)
        ((commonDifferentials.get face).get side)))
    (commonObservations : VectorData (VectorData CoherentNamed 4) count)
    (commonOriginal : ∀ face side, (commonObservations.get face).get side =
      ((commonPrograms.get face).get side).output)
    (opposite : ∀ pair ∈ checked.radialPairs,
      Scaled.FrameChange.Source.Opposite commonForms
        (fun occurrence => (commonCurves.get occurrence.1).get occurrence.2)
        (fun occurrence => (commonDifferentials.get occurrence.1).get occurrence.2) pair.1 pair.2)
    (stationary : ∀ face time, 0 ≤ time → time ≤ 1 →
      ((commonDifferentials.get face).get 3).tangent time = 0)
    (fullFrame : RefinementProgram.OutputSumAddition (Family.SourceComparison.occurrenceProgram programs)
      (Family.SourceComparison.occurrenceProgram commonPrograms) angularPrograms
      (Family.SourceComparison.occurrences cells faces))
    (outerFrame : RefinementProgram.OutputSumAddition (Family.SourceComparison.occurrenceProgram programs)
      (Family.SourceComparison.occurrenceProgram commonPrograms) angularPrograms checked.radialBoundary)
    (collapsed : CoherentNamed)
    (collapsedOriginal : collapsed = RefinementProgram.outputSum
      ((Incidence.radialCollapsed owner).map (Family.SourceComparison.occurrenceProgram commonPrograms)))
    {geodesicPrograms ordinaryPrograms : (Fin count × Fin 4) → RefinementProgram}
    (boundary : RefinementProgram.OutputSumAddition geodesicPrograms ordinaryPrograms
      (Family.SourceComparison.occurrenceProgram programs) checked.radialBoundary)
    (positive corners source target : CoherentNamed) (positive_eq : positive = CoherentNamed.neg retained.area)
    (source_eq : source = CoherentNamed.add (CoherentNamed.add positive boundary.first) corners)
    (target_eq : target = CoherentNamed.add (CoherentNamed.add boundary.second corners)
      (CoherentNamed.add outerFrame.third (CoherentNamed.neg fullFrame.third))) :
    Equivalence.NamedEquivalent source.name target.name := by
  have collapsedEq : collapsed = RefinementProgram.outputSum
      (faces.map fun face => (commonPrograms.get face).get 3) := by
    apply collapsedOriginal.trans
    apply congrArg RefinementProgram.outputSum
    rewrite [facesOriginal]
    dsimp only [Incidence.radialCollapsed]
    rewrite [OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn]
    rfl
  let erased := Family.SourceComparison.radial_collapsed_zero faces commonForms commonCurves
    commonDifferentials commonPrograms (fun face => commonAdmitted face 3) commonObservations
    (fun face => commonOriginal face 3) stationary collapsed collapsedEq
  let joined := RefinementProgram.appendObservations (Family.SourceComparison.occurrenceProgram commonPrograms)
    (fun occurrence => (commonObservations.get occurrence.1).get occurrence.2)
    (fun occurrence => commonOriginal occurrence.1 occurrence.2)
    checked.radialBoundary (Incidence.radialCollapsed owner) outerFrame.second collapsed
    outerFrame.second_eq collapsedOriginal
  have incidence : List.Perm (Family.SourceComparison.occurrences cells faces)
      ((checked.radialBoundary ++ Incidence.radialCollapsed owner) ++
        checked.radialPairs.flatMap (fun pair => [pair.1, pair.2])) := by
    rewrite [facesOriginal]
    exact checked.radial_occurrence_permutation
  have sewn := Scaled.FrameChange.Source.sewn_ofBank
    (source := Family.SourceComparison.occurrenceProgram programs)
    (common := Family.SourceComparison.occurrenceProgram commonPrograms) (correction := angularPrograms)
    (commonForms := commonForms)
    (commonCurves := fun occurrence => (commonCurves.get occurrence.1).get occurrence.2)
    (commonDifferentials := fun occurrence => (commonDifferentials.get occurrence.1).get occurrence.2)
    (commonAdmission := fun occurrence => commonAdmitted occurrence.1 occurrence.2)
    (commonOutputs := fun occurrence => (commonObservations.get occurrence.1).get occurrence.2)
    (common_eq := fun occurrence => commonOriginal occurrence.1 occurrence.2)
    (Family.SourceComparison.occurrences cells faces)
    (checked.radialBoundary ++ Incidence.radialCollapsed owner) checked.radialPairs fullFrame incidence
    opposite joined.1 joined.2.property
  have activeCommon := joined.2.val.trans
    ((Congruence.coherentAdd_respects outerFrame.second outerFrame.second collapsed
      (CoherentNamed.Coherence.exact 0) (Equivalence.NamedEquivalent.refl _) erased).trans
        (Arithmetic.Add.coherentAdd_zero_right outerFrame.second))
  have sameInventory : retained.sides = fullFrame.first :=
    (retained.sides_eq.trans (congrArg RefinementProgram.outputSum
      (Family.SourceComparison.occurrences_programs cells programs faces)).symm).trans
        fullFrame.first_eq.symm
  have adoptedInventory := Eq.ndrec
    (motive := fun output => Equivalence.NamedEquivalent retained.sides.name output.name)
    (Equivalence.NamedEquivalent.refl retained.sides.name) sameInventory
  have stokes := retained.comparison.trans (adoptedInventory.trans (sewn.trans
    (Congruence.coherentAdd_respects joined.1 outerFrame.second fullFrame.third fullFrame.third
      activeCommon (Equivalence.NamedEquivalent.refl _))))
  have sameOuter : boundary.third = outerFrame.first :=
    boundary.third_eq.trans outerFrame.first_eq.symm
  have adoptedOuter := Eq.ndrec
    (motive := fun output => Equivalence.NamedEquivalent boundary.third.name output.name)
    (Equivalence.NamedEquivalent.refl boundary.third.name) sameOuter
  have geodesic := boundary.equivalent.trans
    (Congruence.coherentAdd_respects boundary.second boundary.second boundary.third
      (CoherentNamed.add outerFrame.second outerFrame.third) (Equivalence.NamedEquivalent.refl _)
      (adoptedOuter.trans outerFrame.equivalent))
  have assembled := frame_cancel retained.area positive boundary.first boundary.second outerFrame.second
    fullFrame.third outerFrame.third corners positive_eq stokes geodesic
  let beginning := Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent source.name output.name)
    (Equivalence.NamedEquivalent.refl source.name) source_eq
  let ending := Eq.ndrec (motive := fun output => Equivalence.NamedEquivalent output.name target.name)
    (Equivalence.NamedEquivalent.refl target.name) target_eq
  exact beginning.trans (assembled.trans ending)

/-- An actual original internal pair together with its membership in the retained ordered pair inventory. -/
abbrev InternalPair {Item : Type} (pairs : List (Item × Item)) :=
  { pair : Item × Item // pair ∈ pairs }

section Intrinsic

variable {Item : Type} {parameter : Rational}
variable (programs : Item → RefinementProgram) (curves : Item → RationalCurve)
variable (differentials : ∀ item, (curves item).Differential)
variable (accelerations : ∀ item, (differentials item).tangentCurve.Differential)
variable (starts stops : Item → Rational) (pairs : List (Item × Item))
variable (metrics nativeMetrics : InternalPair pairs → Field) (maps : InternalPair pairs → Point.RationalMap)
variable (mapExpressions : ∀ seam, Point.RationalMap.Expressions (maps seam))
variable (pullbacks : ∀ seam, Field.Pullback (metrics seam) (mapExpressions seam))
variable (targetPartials : ∀ seam, Field.Expressions (metrics seam))
variable (sourcePartials : ∀ seam, Field.Expressions (nativeMetrics seam))
variable (pullbackPartials : ∀ seam, Field.Expressions (pullbacks seam).source)
variable (targetExpressions : ∀ seam, Expressions (metrics seam) (targetPartials seam))
variable (sourceExpressions : ∀ seam, Expressions (nativeMetrics seam) (sourcePartials seam))
variable (pullbackExpressions : ∀ seam, Expressions (pullbacks seam).source (pullbackPartials seam))
variable (targetDensities sourceDensities pullbackDensities : InternalPair pairs → RationalFunction 2)
variable (targetFactors : ∀ seam,
  Field.DeterminantFactor.Factorization (metrics seam) parameter (targetDensities seam))
variable (sourceFactors : ∀ seam,
  Field.DeterminantFactor.Factorization (nativeMetrics seam) parameter (sourceDensities seam))
variable (pullbackFactors : ∀ seam,
  Field.DeterminantFactor.Factorization (pullbacks seam).source parameter (pullbackDensities seam))
variable (sourceTimes targetTimes : InternalPair pairs → Rational → Rational)
variable (points : InternalPair pairs → Rational → Point Rational)
variable (sourceTimeOriginal : ∀ seam unit,
  starts seam.val.1 + (stops seam.val.1 - starts seam.val.1) * (1 - unit) = sourceTimes seam unit)
variable (targetTimeOriginal : ∀ seam unit,
  starts seam.val.2 + (stops seam.val.2 - starts seam.val.2) * unit = targetTimes seam unit)
variable (mapDomains : ∀ seam unit, 0 ≤ unit → unit ≤ 1 → (mapExpressions seam).Admitted (points seam unit))
variable (mapData : ∀ seam unit lower upper,
  Point.RationalMap.Differential (mapExpressions seam) (points seam unit) (mapDomains seam unit lower upper))
variable (targetDomains : ∀ seam unit lower upper, (metrics seam).Admitted (mapData seam unit lower upper).image)
variable (sourceDomains : ∀ seam unit, 0 ≤ unit → unit ≤ 1 → (nativeMetrics seam).Admitted (points seam unit))
variable (targetData : ∀ seam unit lower upper,
  Field.Differential (metrics seam) (mapData seam unit lower upper).image (targetDomains seam unit lower upper))
variable (sourceData : ∀ seam unit lower upper,
  Field.Differential (nativeMetrics seam) (points seam unit) (sourceDomains seam unit lower upper))
variable (pullbackDomains : ∀ seam unit, 0 ≤ unit → unit ≤ 1 →
  (pullbacks seam).source.Admitted (points seam unit))
variable (pullbackData : ∀ seam unit lower upper,
  Field.Differential (pullbacks seam).source (points seam unit) (pullbackDomains seam unit lower upper))
variable (pullbackConnections : ∀ seam unit lower upper, Connection (pullbackData seam unit lower upper))
variable (pullbackRetained : ∀ seam unit lower upper,
  (pullbackData seam unit lower upper).expressions = pullbackPartials seam)
variable (sourceForms : ∀ seam unit lower upper,
  (sourceData seam unit lower upper).form = (pullbackData seam unit lower upper).form)
variable (sourceFirsts : ∀ seam unit lower upper direction,
  (sourceData seam unit lower upper).first.get direction = (pullbackData seam unit lower upper).first.get direction)
variable (pullbackDefined : ∀ seam unit, 0 ≤ unit → unit ≤ 1 →
  (pullbackDensities seam).Defined (Point.environment (points seam unit)))
variable (pullbackPositive : ∀ seam unit, 0 ≤ unit → unit ≤ 1 →
  0 < (pullbackDensities seam).eval (Point.environment (points seam unit)))
variable (targetConnections : ∀ seam unit lower upper, Connection (targetData seam unit lower upper))
variable (sourceConnections : ∀ seam unit lower upper, Connection (sourceData seam unit lower upper))
variable (targetRetained : ∀ seam unit lower upper,
  (targetData seam unit lower upper).expressions = targetPartials seam)
variable (sourceRetained : ∀ seam unit lower upper,
  (sourceData seam unit lower upper).expressions = sourcePartials seam)
variable (targetDefined : ∀ seam unit lower upper,
  (targetDensities seam).Defined (Point.environment (mapData seam unit lower upper).image))
variable (sourceDefined : ∀ seam unit, 0 ≤ unit → unit ≤ 1 →
  (sourceDensities seam).Defined (Point.environment (points seam unit)))
variable (targetPositive : ∀ seam unit lower upper,
  0 < (targetDensities seam).eval (Point.environment (mapData seam unit lower upper).image))
variable (sourcePositive : ∀ seam unit, 0 ≤ unit → unit ≤ 1 →
  0 < (sourceDensities seam).eval (Point.environment (points seam unit)))
variable (orientation : ∀ seam unit lower upper, 0 < (mapData seam unit lower upper).factor)
variable (speeds speedDerivatives : InternalPair pairs → Rational → Rational)
variable (speedNonzero : ∀ seam unit, 0 ≤ unit → unit ≤ 1 → speeds seam unit ≠ 0)
variable (widths : ∀ seam unit, 0 ≤ unit → unit ≤ 1 →
  speeds seam unit * (stops seam.val.2 - starts seam.val.2) = (-1) * (stops seam.val.1 - starts seam.val.1))
variable (sourceDefinedCurve : ∀ seam unit, 0 ≤ unit → unit ≤ 1 →
  (curves seam.val.1).denominatorAt (sourceTimes seam unit) ≠ 0)
variable (targetDefinedCurve : ∀ seam unit, 0 ≤ unit → unit ≤ 1 →
  (curves seam.val.2).denominatorAt (targetTimes seam unit) ≠ 0)
variable (sourcePoint : ∀ seam unit, 0 ≤ unit → unit ≤ 1 →
  (⟨((curves seam.val.1).point (sourceTimes seam unit)).re,
    ((curves seam.val.1).point (sourceTimes seam unit)).im⟩ : Point Rational) = points seam unit)
variable (targetPoint : ∀ seam unit lower upper,
  (⟨((curves seam.val.2).point (targetTimes seam unit)).re,
    ((curves seam.val.2).point (targetTimes seam unit)).im⟩ : Point Rational) = (mapData seam unit lower upper).image)
variable (velocities : ∀ seam unit lower upper,
  (⟨((differentials seam.val.2).tangent (targetTimes seam unit)).re,
    ((differentials seam.val.2).tangent (targetTimes seam unit)).im⟩ : Point Rational) =
    transform (mapData seam unit lower upper).jacobian
      ⟨speeds seam unit * ((differentials seam.val.1).tangent (sourceTimes seam unit)).re,
        speeds seam unit * ((differentials seam.val.1).tangent (sourceTimes seam unit)).im⟩)
variable (jets : ∀ seam unit lower upper,
  (⟨((accelerations seam.val.2).tangent (targetTimes seam unit)).re,
    ((accelerations seam.val.2).tangent (targetTimes seam unit)).im⟩ : Point Rational) =
    (mapData seam unit lower upper).pushforwardDerivative
      ⟨speeds seam unit * ((differentials seam.val.1).tangent (sourceTimes seam unit)).re,
        speeds seam unit * ((differentials seam.val.1).tangent (sourceTimes seam unit)).im⟩
      ⟨speeds seam unit * ((differentials seam.val.1).tangent (sourceTimes seam unit)).re,
        speeds seam unit * ((differentials seam.val.1).tangent (sourceTimes seam unit)).im⟩
      ⟨speeds seam unit * speeds seam unit * ((accelerations seam.val.1).tangent (sourceTimes seam unit)).re +
          speedDerivatives seam unit * ((differentials seam.val.1).tangent (sourceTimes seam unit)).re,
        speeds seam unit * speeds seam unit * ((accelerations seam.val.1).tangent (sourceTimes seam unit)).im +
          speedDerivatives seam unit * ((differentials seam.val.1).tangent (sourceTimes seam unit)).im⟩)
variable (sourceAdmissions : ∀ seam, (programs seam.val.1).Admits
  (Geodesic.curveExpression (sourceFactors seam) (sourceExpressions seam)
    (differentials seam.val.1) (accelerations seam.val.1) (starts seam.val.1) (stops seam.val.1)))
variable (targetAdmissions : ∀ seam, (programs seam.val.2).Admits
  (Geodesic.curveExpression (targetFactors seam) (targetExpressions seam)
    (differentials seam.val.2) (accelerations seam.val.2) (starts seam.val.2) (stops seam.val.2)))

include maps mapExpressions pullbacks targetPartials sourcePartials targetExpressions sourceExpressions
include targetDensities sourceDensities targetFactors sourceFactors sourceTimes targetTimes points
include sourceTimeOriginal targetTimeOriginal mapDomains mapData targetDomains sourceDomains targetData sourceData
include targetConnections sourceConnections targetRetained sourceRetained targetDefined sourceDefined
include pullbackExpressions pullbackFactors pullbackDomains pullbackData pullbackConnections pullbackRetained
include sourceForms sourceFirsts pullbackDefined pullbackPositive
include targetPositive sourcePositive orientation speeds speedDerivatives speedNonzero widths
include sourceDefinedCurve targetDefinedCurve sourcePoint targetPoint velocities jets sourceAdmissions targetAdmissions

/-- Sew the original intrinsic face-side inventory to its retained outer word through genuine charted reverse jets.

Each actual internal pair retains its two original curves, interval and
acceleration caches, chart pullback, local positive densities and independent
programme admissions. The original native metric is retained separately from
the pullback; their actual metric and first-jet caches derive equality of
the intrinsic reading without a whole-field identity. Their two complete original observations feed
`reverse_zero`; no pair-source cancellation is an input. The existing
finite sewing operation retains the incidence permutation, outer order and
multiplicities, and both supplied whole outputs. No programme, observation
or whole output is reconstructed.
-/
def sewn (observations : ∀ item, (programs item).Observation) (inventory outer : List Item)
    (incidence : List.Perm inventory (outer ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (sourceOutput outerOutput : CoherentNamed)
    (sourceOriginal : sourceOutput = RefinementProgram.outputSum (inventory.map programs))
    (outerOriginal : outerOutput = RefinementProgram.outputSum (outer.map programs)) :
    Equivalence.NamedEquivalent sourceOutput.name outerOutput.name :=
  RefinementProgram.outputSum_sewn_zero_ofObservations programs
    (fun item => (observations item).output) (fun item => (observations item).output_original)
    inventory outer pairs incidence (fun pair member =>
      let seam : InternalPair pairs := ⟨pair, member⟩
      reverse_zero (pullbackExpressions := pullbackExpressions seam) (pullbackFactor := pullbackFactors seam)
        (pullbackDomains := pullbackDomains seam) (pullbackData := pullbackData seam)
        (pullbackConnections := pullbackConnections seam) (pullbackRetained := pullbackRetained seam)
        (sourceForms := sourceForms seam) (sourceFirsts := sourceFirsts seam)
        (pullbackDefined := pullbackDefined seam) (pullbackPositive := pullbackPositive seam)
        (pullbacks seam) (targetExpressions seam) (sourceExpressions seam)
        (targetFactors seam) (sourceFactors seam)
        (differentials pair.1) (differentials pair.2) (accelerations pair.1) (accelerations pair.2)
        (starts pair.1) (stops pair.1) (starts pair.2) (stops pair.2)
        (sourceTimes seam) (targetTimes seam) (points seam) (sourceTimeOriginal seam) (targetTimeOriginal seam)
        (mapDomains seam) (mapData seam) (targetDomains seam) (sourceDomains seam) (targetData seam) (sourceData seam)
        (targetConnections seam) (sourceConnections seam) (targetRetained seam) (sourceRetained seam)
        (targetDefined seam) (sourceDefined seam) (targetPositive seam) (sourcePositive seam) (orientation seam)
        (speeds seam) (speedDerivatives seam) (speedNonzero seam) (widths seam)
        (sourceDefinedCurve seam) (targetDefinedCurve seam) (sourcePoint seam) (targetPoint seam)
        (velocities seam) (jets seam) (programs pair.1) (programs pair.2)
        (sourceAdmissions seam) (targetAdmissions seam) (observations pair.1) (observations pair.2))
    sourceOutput outerOutput sourceOriginal outerOriginal

end Intrinsic

/-- Sew original intrinsic source observations from their actual retained charted-reversal data.

Each internal pair is indexed by the original curve, acceleration,
programme and metric banks. Its retained data derive cancellation of the
two supplied complete observations. The original finite sewing operation
then adopts both whole outputs and the actual signed occurrence order;
neither pair cancellation nor a global source comparison is an input.
-/
def sewn_of_reversals {Item : Type} {parameter : Rational}
    (programs : Item → RefinementProgram) (curves : Item → RationalCurve)
    (differentials : ∀ item, (curves item).Differential)
    (accelerations : ∀ item, (differentials item).tangentCurve.Differential)
    (starts stops : Item → Rational) (metrics : Item → Field)
    (partials : ∀ item, Field.Expressions (metrics item))
    (expressions : ∀ item, Expressions (metrics item) (partials item))
    (densities : Item → RationalFunction 2)
    (factors : ∀ item, Field.DeterminantFactor.Factorization (metrics item) parameter (densities item))
    (pairs : List (Item × Item))
    (reversals : ∀ seam : InternalPair pairs,
      ChartedReversal (expressions seam.val.2) (expressions seam.val.1)
        (factors seam.val.2) (factors seam.val.1)
        (differentials seam.val.1) (differentials seam.val.2)
        (accelerations seam.val.1) (accelerations seam.val.2)
        (starts seam.val.1) (stops seam.val.1) (starts seam.val.2) (stops seam.val.2)
        (programs seam.val.1) (programs seam.val.2))
    (observations : ∀ item, (programs item).Observation) (inventory outer : List Item)
    (incidence : List.Perm inventory (outer ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (sourceOutput outerOutput : CoherentNamed)
    (sourceOriginal : sourceOutput = RefinementProgram.outputSum (inventory.map programs))
    (outerOriginal : outerOutput = RefinementProgram.outputSum (outer.map programs)) :
    Equivalence.NamedEquivalent sourceOutput.name outerOutput.name :=
  RefinementProgram.outputSum_sewn_zero_ofObservations programs
    (fun item => (observations item).output) (fun item => (observations item).output_original)
    inventory outer pairs incidence
    (fun pair member => (reversals ⟨pair, member⟩).zero (observations pair.1) (observations pair.2))
    sourceOutput outerOutput sourceOriginal outerOriginal

/-- Descending charted parameter changes sew the same original intrinsic source inventory.

Each paired input retains both original curve and metric jet banks.
Its actual exchanged unit endpoints, signed tangent and finite Taylor
payments derive cancellation of the two complete observations. The
original incidence word and both whole outputs remain unchanged.
-/
def sewn_of_parameterized_reversals {Item : Type} {parameter : Rational}
    (programs : Item → RefinementProgram) (curves : Item → RationalCurve)
    (differentials : ∀ item, (curves item).Differential)
    (accelerations : ∀ item, (differentials item).tangentCurve.Differential)
    (starts stops : Item → Rational) (metrics : Item → Field)
    (partials : ∀ item, Field.Expressions (metrics item))
    (expressions : ∀ item, Expressions (metrics item) (partials item))
    (densities : Item → RationalFunction 2)
    (factors : ∀ item, Field.DeterminantFactor.Factorization (metrics item) parameter (densities item))
    (pairs : List (Item × Item))
    (unitMaps unitTangents : InternalPair pairs → Rational → Rational)
    (reversals : ∀ seam : InternalPair pairs,
      ChartedReversal (expressions seam.val.2) (expressions seam.val.1)
        (factors seam.val.2) (factors seam.val.1)
        (differentials seam.val.1) (differentials seam.val.2)
        (accelerations seam.val.1) (accelerations seam.val.2)
        (starts seam.val.1) (stops seam.val.1) (starts seam.val.2) (stops seam.val.2)
        (programs seam.val.1) (programs seam.val.2) (unitMaps seam) (unitTangents seam))
    (initial : ∀ seam, unitMaps seam 0 = 1) (terminal : ∀ seam, unitMaps seam 1 = 0)
    (inside : ∀ seam unit, 0 ≤ unit → unit ≤ 1 → 0 ≤ unitMaps seam unit ∧ unitMaps seam unit ≤ 1)
    (tangentBounds displacementBounds remainderBounds : InternalPair pairs → Rational)
    (tangentNonnegative : ∀ seam, 0 ≤ tangentBounds seam)
    (remainderNonnegative : ∀ seam, 0 ≤ remainderBounds seam)
    (tangent_le : ∀ seam unit, 0 ≤ unit → unit ≤ 1 → unitTangents seam unit ^ 2 ≤ tangentBounds seam)
    (displacement : ∀ seam first last, 0 ≤ first → first ≤ 1 → 0 ≤ last → last ≤ 1 →
      (unitMaps seam first - unitMaps seam last) ^ 2 ≤ displacementBounds seam * (first - last) ^ 2)
    (remainder : ∀ seam first last, 0 ≤ first → first ≤ 1 → 0 ≤ last → last ≤ 1 →
      (unitMaps seam first - unitMaps seam last - unitTangents seam last * (first - last)) ^ 2 ≤
        remainderBounds seam * (first - last) ^ 4)
    (observations : ∀ item, (programs item).Observation) (inventory outer : List Item)
    (incidence : List.Perm inventory (outer ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (sourceOutput outerOutput : CoherentNamed)
    (sourceOriginal : sourceOutput = RefinementProgram.outputSum (inventory.map programs))
    (outerOriginal : outerOutput = RefinementProgram.outputSum (outer.map programs)) :
    Equivalence.NamedEquivalent sourceOutput.name outerOutput.name :=
  RefinementProgram.outputSum_sewn_zero_ofObservations programs
    (fun item => (observations item).output) (fun item => (observations item).output_original)
    inventory outer pairs incidence
    (fun pair member =>
      let seam : InternalPair pairs := ⟨pair, member⟩
      ChartedReversal.parameterized_zero (unitMaps seam) (unitTangents seam) (reversals seam)
        (initial seam) (terminal seam) (inside seam) (tangentBounds seam) (displacementBounds seam)
        (remainderBounds seam) (tangentNonnegative seam) (remainderNonnegative seam) (tangent_le seam)
        (displacement seam) (remainder seam) (observations pair.1) (observations pair.2))
    sourceOutput outerOutput sourceOriginal outerOriginal

end Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

/-- Three genuine half-minus-exterior source heads identify their excess with the retained physical face source.

The physical source plus the same exterior whole has its independently
derived period comparison. An actual ordering comparison retains the
three exterior occurrences, while the corner whole and excess preserve
their supplied fold equations. Twice the retained half is compared with
that same period; no flat corner sum or excess comparison is assumed.
-/
@[noinline] def excess_of_period (physical exterior half period : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add half half).name period.name)
    (geometric : NamedEquivalent (CoherentNamed.add physical exterior).name period.name)
    (exteriorHeads cornerHeads : Fin 3 → CoherentNamed)
    (exteriorCompared : NamedEquivalent
      (Sum.sumList (([0, 1, 2] : List (Fin 3)).map exteriorHeads)).name exterior.name)
    (cornerOriginal : ∀ position, cornerHeads position =
      CoherentNamed.add half (CoherentNamed.neg (exteriorHeads position)))
    (cornerWhole : CoherentNamed)
    (cornerWholeOriginal : cornerWhole = Sum.sumList (([0, 1, 2] : List (Fin 3)).map cornerHeads))
    (excess : CoherentNamed) (excessOriginal : excess = CoherentNamed.add cornerWhole (CoherentNamed.neg half)) :
    NamedEquivalent excess.name physical.name := by
  let threeHalves := Sum.sumList (([0, 1, 2] : List (Fin 3)).map (fun _ => half))
  let previous := Sum.sumList (([0, 1, 2] : List (Fin 3)).map exteriorHeads)
  let negativeExterior := CoherentNamed.neg exterior
  let cornerCompared := Sum.difference_ofObservations (fun _ : Fin 3 => half) exteriorHeads cornerHeads
    (fun position first last head firstOriginal lastOriginal headOriginal => by
      cases firstOriginal
      cases lastOriginal
      have read := headOriginal.trans (cornerOriginal position)
      cases read
      exact NamedEquivalent.refl _) [0, 1, 2] threeHalves previous cornerWhole rfl rfl cornerWholeOriginal
  have reduced : NamedEquivalent (CoherentNamed.add threeHalves (CoherentNamed.neg half)).name
      (CoherentNamed.add half half).name := by
    let negativeHalf := CoherentNamed.neg half
    let zero := CoherentNamed.Coherence.exact 0
    let last := CoherentNamed.add half zero
    let middle := CoherentNamed.add half last
    let trim := Congruence.coherentAdd_respects half half middle (CoherentNamed.add half half)
      (NamedEquivalent.refl _) (Congruence.coherentAdd_respects half half last half
        (NamedEquivalent.refl _) (Add.coherentAdd_zero_right half))
    let associate := (Add.coherentAdd_assoc half half half).symm
    let remove := (Add.coherentAdd_assoc (CoherentNamed.add half half) half negativeHalf).trans
      (Add.addRightZero (CoherentNamed.add half half) (CoherentNamed.add half negativeHalf)
        (Neg.coherentAdd_neg_right_ofCaches half negativeHalf rfl))
    exact (Congruence.coherentAdd_respects threeHalves
      (CoherentNamed.add (CoherentNamed.add half half) half) negativeHalf negativeHalf
      (trim.trans associate) (NamedEquivalent.refl _)).trans remove
  let reordered := cornerCompared.trans (Congruence.coherentAdd_respects threeHalves threeHalves
    (CoherentNamed.neg previous) negativeExterior (NamedEquivalent.refl _)
    (coherentNeg_respects_ofCaches previous exterior (CoherentNamed.neg previous) negativeExterior rfl rfl
      exteriorCompared))
  let replace := Congruence.coherentAdd_respects cornerWhole (CoherentNamed.add threeHalves negativeExterior)
    (CoherentNamed.neg half) (CoherentNamed.neg half) reordered (NamedEquivalent.refl _)
  let swap := (Add.coherentAdd_assoc threeHalves negativeExterior (CoherentNamed.neg half)).trans
    ((Congruence.coherentAdd_respects threeHalves threeHalves
      (CoherentNamed.add negativeExterior (CoherentNamed.neg half))
      (CoherentNamed.add (CoherentNamed.neg half) negativeExterior) (NamedEquivalent.refl _)
      (Add.coherentAdd_comm negativeExterior (CoherentNamed.neg half))).trans
        (Add.coherentAdd_assoc threeHalves (CoherentNamed.neg half) negativeExterior).symm)
  let units := Congruence.coherentAdd_respects (CoherentNamed.add threeHalves (CoherentNamed.neg half))
    (CoherentNamed.add half half) negativeExterior negativeExterior reduced (NamedEquivalent.refl _)
  let samePeriod := Congruence.coherentAdd_respects (CoherentNamed.add half half) period
    negativeExterior negativeExterior twiceHalf (NamedEquivalent.refl _)
  let substitute := Congruence.coherentAdd_respects period (CoherentNamed.add physical exterior)
    negativeExterior negativeExterior geometric.symm (NamedEquivalent.refl _)
  let cancel := (Add.coherentAdd_assoc physical exterior negativeExterior).trans
    (Add.addRightZero physical (CoherentNamed.add exterior negativeExterior)
      (Neg.coherentAdd_neg_right_ofCaches exterior negativeExterior rfl))
  let result := replace.trans (swap.trans (units.trans (samePeriod.trans (substitute.trans cancel))))
  exact Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent head.name physical.name)
    result excessOriginal.symm

end Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source
