module
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
public import Purelib.Polynomial.Dense.Gaussian.Approximation
import Purelib.Approximation.Gaussian.Sequence.Equivalence
public import Purelib.Approximation.Gaussian.Sequence.Name.Exact
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Sequence
import Purelib.Data.Rat.Geometric.QuarterRadius
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Bounds.AccuracyRadius
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Residual
import Purelib.Polynomial.Winding.Box.Basic
import Purelib.Polynomial.Winding.Box.Residual
import Purelib.RootIsolation.State.WindingOne.Basic
public import Purelib.RootIsolation.Track.Refinement
import Purelib.Tactic.Ring
public import Purelib.Algebra.Ring.Normalization
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Rat.Bounds

open Purelib.Polynomial.Dense.Gaussian.Bounds

open Purelib.Data.Rat.Fraction.Order

open Purelib.Approximation.Rational.Geometric

/-!
# Coherent names from deterministic shrinking root tracks

The raw box bridge exposes a productive arithmetic cursor, but its process
state type also contains unrelated winding boxes.  Here we instead follow one
explicit recursive refinement chain.  Its anchors form a finite progressive
approximation because every later box refines every earlier box and its
diagonal is bounded by an explicit quarter-geometric allowance.  This yields
a genuine coherent CCL name without selecting a completed root.
-/

namespace Purelib.Riemann.RootContinuation.CoherentRoot

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

open Purelib.Algebra.Ring

section
open Purelib.Approximation
/-- Finite Gaussian samples with explicit refinement and geometric error bounds. -/
public abbrev Approximation := Gaussian.Sequence.ApproximationData
/-- The coherent arithmetic CCL name type for the resulting approximation. -/
public abbrev CoherentNamed := Gaussian.Name.Coherent.CoherentNamed

end

namespace StateCache

section
open Purelib.Approximation

/-- Build an anchor approximation using the actual retained original root-state cache.

Every sample reads the supplied original cache. Its entries retain their
original-track state equations; a cache miss uses the same total track
calculation. The geometric refinement and error guarantees are unchanged.
-/
@[expose] public def approximation {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) (cache : List (Entry track)) : Approximation :=
  { sample := fun index => (read track index cache).box.anchor
    radiusSq := fun index =>
      quarterRadius (scale track) index
    radiusSq_nonneg := fun index =>
      quarterRadius_nonneg
        (scale_positive track).le index
    later_close := by
      intro earlier later order
      simpa only [read_eq] using
        ((state track earlier).box.normSq_sub_le_diagonalSq
          ((state_refines_of_le track order).contains
            (state track later).box.contains_anchor)
          (state track earlier).box.contains_anchor).trans
            (state_diagonal_le track earlier)
    refineIndex := fun current target _ =>
      Search.firstQuarterBelow (scale track) current target
    refineIndex_ge := fun current target _ =>
      Search.firstQuarterBelow_ge (scale track) current target
    refineIndex_accurate := fun current target positive =>
      Search.firstQuarterBelow_accurate (scale track)
        (scale_positive track).le current target positive
    centerBound := ambient.normSqBound
    centerBound_nonneg := ambient.normSqBound_nonneg
    sample_bounded := by
      intro index
      simpa only [read_eq] using ambient.normSq_le_normSqBound
        ((state track index).refinesAmbient.contains
          (state track index).box.contains_anchor) }

end

end StateCache

section
open Purelib.Approximation
/-- Construct the anchor approximation with its explicit geometric squared-error bound.

A shared 64-entry thunk prefix reuses refinement work. The retained boxes certify later-sample closeness and ambient
bounds, and finite quarter-radius search supplies refinement indices. -/
@[expose] public def approximation {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) : Approximation :=
  let cache := StateCache.buildPrefix 64 (StateCache.first track)
  StateCache.approximation track cache

/-- Convert the deterministic root-track approximation to a coherent arithmetic CCL name.

The original approximation, including its retained shared thunk cache,
is passed to the existing coherent-name construction. No completed
root or replacement sample sequence is selected. -/
@[expose] public def named {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) : CoherentNamed :=
  Gaussian.Name.Coherent.CoherentNamed.ofApproximation
    (approximation track)

end

/-- Each approximation sample is the anchor of the root box at that exact index.

Every retained cache entry identifies the original state at its index,
and a miss evaluates that same total state program. Taking the box
anchor therefore preserves the displayed sample exactly. -/
@[simp] public theorem approximation_sample {polynomial : GaussianPolynomial}
    {ambient : Box} (track : WindingOneTrack polynomial ambient)
    (index : Nat) :
    (approximation track).sample index = (state track index).box.anchor := by
  change (StateCache.read track index _).box.anchor = _
  rw [StateCache.read_eq]

section
open Purelib.Polynomial
/-- Every state retains quadrupled boundary winding four for the original polynomial.

Every original state retains its winding-one certificate for the same
polynomial and box. Its raw quadrupled winding is consequently four
at every natural state index. -/
public theorem state_winding {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) (index : Nat) :
    Winding.Box.Basic.quadrupledBoxWinding polynomial (state track index).box = 4 :=
  (state track index).rawWindingFour

/-- Multiply the coefficient-computed ambient Lipschitz bound by the initial squared diagonal.

The original ambient Lipschitz bound multiplies the initial squared
diagonal scale. Those same polynomial and box observations determine
the retained quarter-geometric residual allowance. -/
@[expose] public def residualScale (polynomial : GaussianPolynomial) (ambient : Box)
    (track : WindingOneTrack polynomial ambient) : Coordinate :=
  Box.denseLipschitzBound polynomial ambient * scale track

end

/-- The retained residual scale is at least the same original initial squared diagonal.

The owned box Lipschitz bound has scalar floor one. This lower bound
therefore uses only the original source geometry, independently of any
coefficient calculation or target translation.
-/
public theorem scale_le_residualScale (polynomial : GaussianPolynomial) (ambient : Box)
    (track : WindingOneTrack polynomial ambient) : scale track ≤ residualScale polynomial ambient track := by
  change scale track ≤ Box.denseLipschitzBound polynomial ambient * scale track
  have floor : 1 ≤ Box.denseLipschitzBound polynomial ambient :=
    Purelib.Data.Rat.Fraction.Order.Basic.le_max_left _ _
  exact (show scale track = 1 * scale track by ring1).trans_le
    (Arithmetic.mul_le_mul_of_nonneg_right_direct floor (scale_positive track).le)

open Purelib.Data in
open Purelib.Polynomial in
/-- The geometric polynomial-residual scale is nonnegative.

Both the original ambient Lipschitz bound and initial diagonal scale
are positive. Their original rational product is therefore nonnegative. -/
public theorem residualScale_nonneg (polynomial : GaussianPolynomial) (ambient : Box)
    (track : WindingOneTrack polynomial ambient) :
    0 <= residualScale polynomial ambient track :=
  Arithmetic.mul_nonneg_direct
    (Box.denseLipschitzBound_pos polynomial ambient).le
    (scale_positive track).le

open Purelib.Approximation in
open Purelib.Data in
open Purelib.Polynomial in
/-- Every finite anchor sample has a geometrically shrinking polynomial residual.

For a positive-degree polynomial, retained winding and nested-box certificates bound the sample's evaluation quadrance
by the ambient residual scale times quarter-geometric decay. -/
public theorem sample_residual_le {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient)
    (degreePositive : 0 < polynomial.natDegree) (index : Nat) :
    Gaussian.Norm.Basic.normSq
        (polynomial.eval ((approximation track).sample index)) <=
      quarterRadius
        (residualScale polynomial ambient track) index := by
  have residual :=
    Winding.Box.Residual.anchor_residual_le_of_quadrupledBoxWinding_ne_zero
      polynomial degreePositive (state track index).refinesAmbient
      (state track index).proper (by
        rw [(state track index).rawWindingFour]
        decide)
  have scaledDiagonal :
      Box.denseLipschitzBound polynomial ambient *
          (state track index).box.diagonalSq <=
        Box.denseLipschitzBound polynomial ambient *
          quarterRadius (scale track) index :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct
      (state_diagonal_le track index)
      (Box.denseLipschitzBound_pos
        polynomial ambient).le
  calc
    Gaussian.Norm.Basic.normSq
        (polynomial.eval ((approximation track).sample index)) <=
        Box.Residual.anchorResidualBound polynomial ambient
          (state track index).box := by
      simpa only [approximation_sample] using residual
    _ <= Box.denseLipschitzBound polynomial ambient *
          quarterRadius (scale track) index :=
      scaledDiagonal
    _ = quarterRadius
          (residualScale polynomial ambient track) index := by
      rw [quarterRadius_eq_mul_pow,
        quarterRadius_eq_mul_pow]
      unfold residualScale
      ring1

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Rational

open Purelib.Approximation in
open Purelib.Data in
set_option genInjectivity false in
/-- A coherent root name with its exact track identity and finite residual certificate.

The positive degree and pointwise geometric evaluation bound certify the displayed samples without selecting a completed
root. -/
public structure CertifiedName {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) where
  /-- The actual shared original root-state thunk prefix consumed by the approximation. -/
  stateCache : List (StateCache.Entry track)
  /-- The retained prefix is the original deterministic 64-entry cache construction. -/
  stateCache_eq : stateCache = StateCache.buildPrefix 64 (StateCache.first track)
  /-- The actual retained anchor approximation and its shared root-state cache. -/
  approximation : Approximation
  /-- The approximation reads the same actual retained original state cache. -/
  approximation_cache : approximation = StateCache.approximation track stateCache
  /-- The retained approximation is the original deterministic root-track construction. -/
  approximation_eq : approximation = CoherentRoot.approximation track
  /-- The retained coherent arithmetic name. -/ value : CoherentNamed
  /-- The original name consumes this exact retained approximation. -/
  value_approximation : value = CoherentNamed.ofApproximation approximation
  /-- The retained name is exactly the name built from this root track. -/ value_eq : value = named track
  /-- The defining polynomial has strictly positive natural degree. -/ degreePositive : 0 < polynomial.natDegree
  /-- Every finite sample satisfies the displayed quarter-geometric polynomial-residual bound. -/ residual : forall
    index,
    Gaussian.Norm.Basic.normSq
        (polynomial.eval ((CoherentRoot.approximation track).sample index)) <=
      quarterRadius
        (residualScale polynomial ambient track) index

constructive_injectivity CertifiedName

/-- Package the original certified root from its exact saved cache and approximation.

The supplied approximation already consumes the retained original thunk
prefix. Every numerical field and the coherent name use that same value;
only the original readback and residual proofs are supplied, without
constructing another approximation or root-state prefix.
-/
@[expose] public def CertifiedName.ofApproximation {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) (degreePositive : 0 < polynomial.natDegree)
    (cached : {entries : List (StateCache.Entry track) //
      entries = StateCache.buildPrefix 64 (StateCache.first track)})
    (retained : {value : Approximation // value = StateCache.approximation track cached.val}) : CertifiedName track :=
  have approximationEq : retained.val = CoherentRoot.approximation track :=
    retained.property.trans (congrArg (StateCache.approximation track) cached.property)
  { stateCache := cached.val
    stateCache_eq := cached.property
    approximation := retained.val
    approximation_cache := retained.property
    approximation_eq := approximationEq
    value := CoherentNamed.ofApproximation retained.val
    value_approximation := rfl
    value_eq := congrArg CoherentNamed.ofApproximation approximationEq
    degreePositive := degreePositive
    residual := sample_residual_le track degreePositive }

/-- Packaging a supplied original approximation retains its same complete thunk prefix. -/
public theorem CertifiedName.ofApproximation_stateCache {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) (degreePositive : 0 < polynomial.natDegree)
    (cached : {entries : List (StateCache.Entry track) //
      entries = StateCache.buildPrefix 64 (StateCache.first track)})
    (retained : {value : Approximation // value = StateCache.approximation track cached.val}) :
    (CertifiedName.ofApproximation track degreePositive cached retained).stateCache = cached.val := rfl

/-- Packaging a supplied original approximation retains that exact numerical value. -/
public theorem CertifiedName.ofApproximation_approximation {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) (degreePositive : 0 < polynomial.natDegree)
    (cached : {entries : List (StateCache.Entry track) //
      entries = StateCache.buildPrefix 64 (StateCache.first track)})
    (retained : {value : Approximation // value = StateCache.approximation track cached.val}) :
    (CertifiedName.ofApproximation track degreePositive cached retained).approximation = retained.val := rfl

/-- Construct the complete original root from a retained whole-identical cache prefix.

The exact prefix equality transports the original approximation and coherent
name records. All stored fields consume that same actual cache, with the
original positive degree and pointwise residual certificate retained. -/
@[expose] public def CertifiedName.ofCache {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) (degreePositive : 0 < polynomial.natDegree)
    (cached : {entries : List (StateCache.Entry track) //
      entries = StateCache.buildPrefix 64 (StateCache.first track)}) : CertifiedName track :=
  let retained := StateCache.approximation track cached.val
  CertifiedName.ofApproximation track degreePositive cached ⟨retained, rfl⟩

/-- Package the original root using its lazy prefix and an optional checked completed-state bank.

The same original prefix builder consumes the supplied actual entries. A
cache miss retains the original lazy refinement, while whole prefix equality
keeps every original root, channel and residual owner unchanged.
-/
@[expose] public def certifiedName {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) (degreePositive : 0 < polynomial.natDegree)
    (cached : Option (List (StateCache.Entry track)) := none) : CertifiedName track :=
  CertifiedName.ofCache track degreePositive
    ⟨StateCache.buildPrefix 64 (StateCache.first track) cached,
      StateCache.buildPrefix_cached_eq_default 64 (StateCache.first track) cached⟩

/-- A checked retained bank preserves the complete original certified root, channel and cache prefix.

The actual stored bank is consumed by the original prefix builder. Its whole
prefix equality transports the full approximation and coherent-name records,
retaining every original parent, state equation and residual certificate.
-/
public theorem certifiedName_cached_eq_default {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) (degreePositive : 0 < polynomial.natDegree)
    (cached : Option (List (StateCache.Entry track))) :
    certifiedName track degreePositive cached = certifiedName track degreePositive none := by
  unfold certifiedName
  apply congrArg (CertifiedName.ofCache track degreePositive)
  apply Subtype.ext
  exact StateCache.buildPrefix_cached_eq_default 64 (StateCache.first track) cached

/-- The absent retained bank preserves every field of the original root construction. -/
public theorem certifiedName_none {polynomial : GaussianPolynomial} {ambient : Box}
    (track : WindingOneTrack polynomial ambient) (degreePositive : 0 < polynomial.natDegree) :
    certifiedName track degreePositive none =
      (let stateCache := StateCache.buildPrefix 64 (StateCache.first track)
       let retained := StateCache.approximation track stateCache
       { stateCache := stateCache
         stateCache_eq := rfl
         approximation := retained
         approximation_cache := rfl
         approximation_eq := rfl
         value := CoherentNamed.ofApproximation retained
         value_approximation := rfl
         value_eq := rfl
         degreePositive := degreePositive
         residual := sample_residual_le track degreePositive }) := rfl

namespace CertifiedName

/-- Read the exact original approximation index represented by an actual original root-name process state.

The complete channel-defining equality transports only the process-state
type. No index is inferred from a numerical reading or operational agreement,
and the original supplied process state is consumed literally.
-/
@[expose] public def stateIndex {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (certificate : CertifiedName track)
    (actual : certificate.value.name.process.State) : Nat :=
  Eq.mp (congrArg (fun value : CoherentNamed => value.name.process.State) certificate.value_approximation) actual

/-- Equality to an original sequence-backed channel transports its scalar refinement-index bound. -/
private theorem stateIndex_refine_ge_of_eq (approximation : Approximation) (channel : CoherentNamed)
    (same : channel = CoherentNamed.ofApproximation approximation)
    (current : channel.name.process.State) (target : Coordinate) (positive : 0 < target) :
    (show Nat from Eq.mp (congrArg (fun value : CoherentNamed => value.name.process.State) same) current) ≤
      (show Nat from Eq.mp (congrArg (fun value : CoherentNamed => value.name.process.State) same)
        (channel.name.process.refine current target positive)) := by
  cases same
  exact approximation.refineIndex_ge current target positive

/-- Refining the actual original root-name state preserves its retained raw-index floor.

The original whole-channel equation transports the exact supplied state and
refinement. The original approximation's scalar refinement bound then applies
without identifying channels from numerical readings.
-/
public theorem stateIndex_refine_ge {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (certificate : CertifiedName track)
    (current : certificate.value.name.process.State) (target : Coordinate) (positive : 0 < target) :
    certificate.stateIndex current ≤
      certificate.stateIndex (certificate.value.name.process.refine current target positive) :=
  stateIndex_refine_ge_of_eq certificate.approximation certificate.value certificate.value_approximation
    current target positive

/-- Read an original root state from the certificate's actual shared cache. -/
@[expose] public def stateAt {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (certificate : CertifiedName track) (index : Nat) :
    WindingOneState polynomial ambient :=
  StateCache.read track index certificate.stateCache

/-- A retained cache read is the original deterministic root state at the requested index. -/
public theorem stateAt_eq {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (certificate : CertifiedName track) (index : Nat) :
    certificate.stateAt index = state track index := StateCache.read_eq track index certificate.stateCache

/-- The actual retained approximation sample is the anchor of its same cached original state. -/
public theorem sample_stateAt {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (certificate : CertifiedName track) (index : Nat) :
    certificate.approximation.sample index = (certificate.stateAt index).box.anchor := by
  rewrite [certificate.approximation_cache]
  rfl

/-- The original cached zero-state box is the same supplied track's initial box. -/
public theorem stateAt_zero_box {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (certificate : CertifiedName track) :
    (certificate.stateAt 0).box = track.initial.box :=
  (congrArg (fun state : WindingOneState polynomial ambient => state.box) (certificate.stateAt_eq 0)).trans rfl

/-- Consecutive actual cached states retain the original strict box nesting. -/
public theorem stateAt_succ_strict {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (certificate : CertifiedName track) (index : Nat) :
    (certificate.stateAt (index + 1)).box.StrictInterior (certificate.stateAt index).box := by
  rw [certificate.stateAt_eq, certificate.stateAt_eq]
  exact state_succ_strict track index

/-- Later actual cached states refine the same earlier cached state at its displayed index. -/
public theorem stateAt_refines {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (certificate : CertifiedName track) {earlier later : Nat}
    (order : earlier ≤ later) : (certificate.stateAt later).box.Refines (certificate.stateAt earlier).box := by
  rw [certificate.stateAt_eq, certificate.stateAt_eq]
  exact state_refines_of_le track order

/-- Each later actual approximation sample belongs to the same earlier cached root-state box. -/
public theorem sample_inside_stateAt {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (certificate : CertifiedName track) {earlier later : Nat}
    (order : earlier ≤ later) : (certificate.stateAt earlier).box.Contains (certificate.approximation.sample later) :=
  Eq.mpr (congrArg (fun point : Gaussian => (certificate.stateAt earlier).box.Contains point)
    (certificate.sample_stateAt later))
      ((certificate.stateAt_refines order).contains (certificate.stateAt later).box.contains_anchor)

/-- Every sample of the retained original root approximation lies in its original ambient box. -/
public theorem sample_inside {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (certificate : CertifiedName track) (index : Nat) :
    ambient.Contains (certificate.approximation.sample index) := by
  rewrite [certificate.approximation_eq, approximation_sample]
  exact (state track index).refinesAmbient.contains (state track index).box.contains_anchor

/-- Every actual cached root sample remains inside its same original initial owner box.

The deterministic state refines the original initial state. Its anchor is
the retained approximation reading, so the same refinement transports its
containment without rebuilding the root cache.
-/
public theorem sample_initial_inside {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (certificate : CertifiedName track) (index : Nat) :
    track.initial.box.Contains (certificate.approximation.sample index) := by
  rewrite [certificate.approximation_eq, approximation_sample]
  exact (state_refines_of_le track (Nat.zero_le index)).contains (state track index).box.contains_anchor

/-- Every possible reading at the original root name belongs to its same original initial box.

The defining whole-channel equality identifies the original sequence-backed
process. Its possibility witness is an actual later retained approximation
sample, whose deterministic state refines that original initial box.
-/
public theorem possible_initial_inside {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (certificate : CertifiedName track) {value : Gaussian}
    (possible : certificate.value.name.process.Possible certificate.value.name.state value) :
    track.initial.box.Contains value := by
  rewrite [certificate.value_approximation] at possible
  change certificate.approximation.Possible 0 value at possible
  rcases possible with ⟨later, _order, rfl⟩
  exact certificate.sample_initial_inside later

/-- Evaluate the defining polynomial using the certificate's actual retained root approximation.

The original root-state cache remains the input to every evaluation sample and
refinement. Coefficient-derived bounds supply the polynomial output allowance.
-/
@[expose] public def evaluation {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (certificate : CertifiedName track) : Approximation :=
  Polynomial.Dense.Gaussian.Approximation.evaluate polynomial ambient certificate.approximation
    certificate.sample_inside

/-- The defining polynomial's retained evaluation is operationally zero at every requested tolerance.

The existing original-track residual certificate supplies the geometric scale.
The comparison computes finite later indices for both independent starts and
bounds every permitted later sample; no sample is claimed to be an exact root.
-/
@[expose] public def evaluation_zero {polynomial : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack polynomial ambient} (certificate : CertifiedName track) :
    Equivalence.NamedEquivalent certificate.evaluation.toNamed
      (CoherentNamed.Coherence.exact 0).name := by
  have residual : ∀ index, Purelib.Data.Gaussian.Norm.Basic.normSq
      (certificate.evaluation.sample index - 0) ≤
        quarterRadius (residualScale polynomial ambient track) index := by
    intro index
    change Purelib.Data.Gaussian.Norm.Basic.normSq
      (polynomial.eval (certificate.approximation.sample index) - 0) ≤ _
    rewrite [Normalization.sub_zero, certificate.approximation_eq]
    exact certificate.residual index
  exact Equivalence.NamedEquivalent.trans
    (Equivalence.Equivalent.toNamed
      (Sequence.Equivalence.equivalent_constant certificate.evaluation 0
        (residualScale polynomial ambient track) (residualScale_nonneg polynomial ambient track) residual))
    (Equivalence.NamedEquivalent.symm
      (Sequence.Name.Exact.exact_toConstantNamed 0))

end CertifiedName

end Purelib.Riemann.RootContinuation.CoherentRoot
