module

public import Purelib.Curves.Hyperelliptic.Preparation.Path.RootTransport.Projection.Trace
public import Purelib.RootIsolation.Owner.Family.Transport
import Purelib.Geometry.Rational.Box.Refinement

/-! # Root and fibre handoff at a shared vertex of original affine legs -/

namespace Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Bivariate.Basic (DenseBivariate)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Elimination.Axis.Certificate.AxisSafeCuts (AxisEliminationCertificate)
open Purelib.RootIsolation
open Owner.Family.Basic (OwnerFamily)
open Owner.Family.Transport (castOwnerFamily castOwnerFamily_owner_box)

variable {family : DenseBivariate Canonical} {origin direction nextOrigin nextDirection : Canonical}
  {interval nextInterval : Interval.Bounds}
  {first : Prepared family origin direction interval} {next : Prepared family nextOrigin nextDirection nextInterval}

/-- Cache the original squarefree input and elimination together for polynomial reindexing. -/
private abbrev FibreCache (polynomial : CoefficientPolynomial) :=
  (input : FTA.Squarefree.Input polynomial) ×
    {elimination : AxisEliminationCertificate polynomial input.eliminationDegree // elimination = input.elimination}

/-- Reindex a retained fibre along exact polynomial equality without recomputing its elimination. -/
public def RootFibre.reindex {start finish : Rational}
    (fibre : RootFibre first start) (same : first.polynomialAt start = next.polynomialAt finish) :
    RootFibre next finish :=
  let cache : FibreCache (first.polynomialAt start) :=
    ⟨fibre.input, ⟨fibre.elimination, fibre.elimination_eq⟩⟩
  let kept := Eq.mp (congrArg FibreCache same) cache
  ⟨kept.1, kept.2.val, kept.2.property⟩

/-- The two dependent projections of a reindexed fibre cache are exactly the old projections. -/
private theorem fibreCache_heq {left right : CoefficientPolynomial}
    (cache : FibreCache left) (same : left = right) :
    HEq (Eq.mp (congrArg FibreCache same) cache).1 cache.1 ∧
      HEq (Eq.mp (congrArg FibreCache same) cache).2.val cache.2.val := by
  cases same
  exact ⟨HEq.rfl, HEq.rfl⟩

/-- The next leg's fibre cache reads the same retained squarefree input and axis elimination. -/
public theorem RootFibre.reindex_cache {start finish : Rational}
    (fibre : RootFibre first start) (same : first.polynomialAt start = next.polynomialAt finish) :
    HEq (fibre.reindex same).input fibre.input ∧ HEq (fibre.reindex same).elimination fibre.elimination :=
  fibreCache_heq ⟨fibre.input, ⟨fibre.elimination, fibre.elimination_eq⟩⟩ same

variable {bounds : next.RootBounds} {budget : RootStepBudget bounds}
  {start : Rational} {count : Nat} {fibre : RootFibre next start} {inside : nextInterval.Contains start}
  {polynomial : CoefficientPolynomial}

set_option genInjectivity false in
/-- Restart the actual preceding owner family at the next leg's common endpoint.

The old and new affine preparations can have independent bounds. The
endpoint polynomial equality only changes the displayed polynomial index.
Every new-radius owner retains an actual winding refinement common to
its original old box and its new paid box, with the same finite root label.
-/
public structure RootHinge (source : OwnerFamily polynomial count)
    (same : polynomial = next.polynomialAt start) (fibre : RootFibre next start)
    (budget : RootStepBudget bounds) (inside : nextInterval.Contains start) where
  /-- Per-index restart originating in the exact previous terminal owner. -/
  entries : DependentVector (fun index : Fin count => RootStepBudget.Recentered budget inside
    (fibre.restartTrack ((castOwnerFamily same source).owner index)))
  /-- Distinct original labels retain distinct restarted boxes. -/
  separated : ∀ left right : Fin count, left ≠ right →
    (entries.get left).owner.val.box.Separated (entries.get right).owner.val.box

namespace RootHinge

variable {source : OwnerFamily polynomial count} {same : polynomial = next.polynomialAt start}

/-- Reuse the actual previous terminal owners and restart their tracks for the next paid budget. -/
public def build (source : OwnerFamily polynomial count) (same : polynomial = next.polynomialAt start)
    (fibre : RootFibre next start) (budget : RootStepBudget bounds) (inside : nextInterval.Contains start) :
    RootHinge source same fibre budget inside := by
  let retained := castOwnerFamily same source
  let entries := DependentVector.ofFn (fun index : Fin count =>
    budget.recenter inside (fibre.restartTrack (retained.owner index)) fibre.input.degreeAtLeastTwo)
  refine ⟨entries, ?_⟩
  intro left right different
  have initial (index : Fin count) :
      (fibre.restartTrack (retained.owner index)).initial.box = (retained.owner index).box :=
    fibre.restartTrack_initialBox _
  have apart := Eq.mpr (congrArg₂ Box.Separated (initial left) (initial right))
    (retained.pairwiseSeparated left right different)
  exact (entries.get left).ownersSeparated (entries.get right) fibre.input.degreePositive apart

/-- The next leg starts with the exact stored restarted family in the original degree indexing. -/
public def target (hinge : RootHinge source same fibre budget inside) : budget.Family start count :=
  RootStepBudget.Family.ofCarriers (fun index => (hinge.entries.get index).owner) hinge.separated

/-- The target frame reads the actual restart box of the indexed old terminal owner. -/
public theorem target_box (hinge : RootHinge source same fibre budget inside) (index : Fin count) :
    (hinge.target.atIndex index).val.box = (hinge.entries.get index).owner.val.box := by
  unfold target
  have same := RootStepBudget.Family.atIndex_ofCarriers
    (fun i : Fin count => (hinge.entries.get i).owner) hinge.separated index
  exact congrArg (fun owner : budget.Carrier start => owner.val.box) same

/-- Read the same original winding-one box used to link the two adjacent leg owner boxes. -/
public abbrev commonBox (hinge : RootHinge source same fibre budget inside) (index : Fin count) : Box :=
  (hinge.entries.get index).overlap.refined.box

/-- The common winding box is strictly inside the literal previous owner at the unchanged label. -/
public theorem commonBox_strict_source (hinge : RootHinge source same fibre budget inside) (index : Fin count) :
    (hinge.commonBox index).StrictInterior (source.owner index).box := by
  have exactBox := (fibre.restartTrack_initialBox ((castOwnerFamily same source).owner index)).trans
    (castOwnerFamily_owner_box same source index)
  exact Eq.mp (congrArg (fun box => (hinge.commonBox index).StrictInterior box) exactBox)
    (hinge.entries.get index).overlap.originalStrict

/-- The same common winding box is strictly inside the next leg's actual paid source owner. -/
public theorem commonBox_strict_target (hinge : RootHinge source same fibre budget inside) (index : Fin count) :
    (hinge.commonBox index).StrictInterior (hinge.target.atIndex index).val.box := by
  let restarted := hinge.entries.get index
  have exactBox := (hinge.target_box index).trans (restarted.owner_box.trans restarted.box_eq)
  exact Eq.mpr (congrArg (fun box => (hinge.commonBox index).StrictInterior box) exactBox)
    restarted.overlap.centeredStrict

/-- The new paid frame has computed width and distance bounds at the next leg's projection radius. -/
public theorem projectionBounds (baseline : RootStepBudget bounds)
    (hinge : RootHinge source same fibre (baseline.forProjection count) inside) :
    hinge.target.ProjectionBounds baseline.radius := by
  constructor
  · intro index
    rw [hinge.target_box index]
    exact ⟨(hinge.entries.get index).owner_widths.1.le, (hinge.entries.get index).owner_widths.2.le⟩
  · intro left right different leftPoint rightPoint leftInside rightInside
    have initial (index : Fin count) :
        (fibre.restartTrack ((castOwnerFamily same source).owner index)).initial.box = (source.owner index).box :=
      (fibre.restartTrack_initialBox _).trans (castOwnerFamily_owner_box same source index)
    have apart := Eq.mpr (congrArg₂ Box.Separated (initial left) (initial right))
      (source.pairwiseSeparated left right different)
    have leftFits := Eq.mp (congrArg (fun box : Box => box.Contains leftPoint) (hinge.target_box left)) leftInside
    have rightFits := Eq.mp (congrArg (fun box : Box => box.Contains rightPoint) (hinge.target_box right)) rightInside
    exact (hinge.entries.get left).ownersDistanceLower (hinge.entries.get right) baseline fibre.input.degreePositive
      apart (baseline.forProjection_distance count) leftFits rightFits

end RootHinge

end Purelib.Curves.Hyperelliptic.Preparation.Path.Prepared
