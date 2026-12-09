module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Clearance.Pair.Cover.Leaf
public import Purelib.Polynomial.Clearance.Pair.Cover.Prepare
import Purelib.Polynomial.Dense.Gaussian.Components
import Purelib.Polynomial.Dense.Rational.Basic
import Purelib.Polynomial.Geometry.ClearPath

public import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Clearance.Pair.Cover.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Clearance.Pair.Enclosure
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic

open Purelib.Polynomial.Clearance.Pair

@[expose] public section

/-!
Finite coordinate-clearance covers for the actual affine segment polynomial.
The cached cover supplies a root-sample norm bound of linear magnitude;
its finite unresolved cases retain the original positive segment floor.
The imports use finite Horner, interval and quadratic identities only.
-/

namespace Purelib.Riemann.Paths

open Purelib.Polynomial.Geometry.ClearPath (ClearSegment GaussianPolynomial)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)

namespace PreparedTraceClearance

open Purelib.Data.Rat in
/-- The exact closed rational unit interval used for the original trace parameterization. -/
def traceParameters : Interval.Bounds := ⟨0, 1, by decide⟩

open Purelib.Data.Rat in
open Purelib.Polynomial in
/-- Refine the original polynomial-pair clearance leaf by bounded interval bisection, retaining completed leaf
certificates.

Depth zero or a sufficiently small coordinate enclosure returns the original leaf. Otherwise both exact interval halves
are prepared recursively and combined with the retained parent's lower bounds and split cover. -/
def refineTraceClearance
    {realPolynomial imagPolynomial : Dense.Rational.Basic.CoordinatePolynomial}
    {source : Cover.Leaf.Source realPolynomial imagPolynomial}
    {parameters : Interval.Bounds}
    (leaf : Cover.Leaf source parameters) :
    Nat → Cover.Prepare.Prepared source parameters
  | 0 => .ofLeaf leaf
  | depth + 1 =>
      let upper := max
        (max (Fraction.abs leaf.enclosures.realRange.lower) (Fraction.abs leaf.enclosures.realRange.upper))
        (max (Fraction.abs leaf.enclosures.imagRange.lower) (Fraction.abs leaf.enclosures.imagRange.upper))
      if upper ≤ 2 * leaf.coordinateFloor then .ofLeaf leaf
      else
        let left := refineTraceClearance
          (Cover.Leaf.prepare source
            (Interval.Bisection.leftHalf parameters)) depth
        let right := refineTraceClearance
          (Cover.Leaf.prepare source
            (Interval.Bisection.rightHalf parameters)) depth
        ⟨max leaf.normFloor (min left.normFloor right.normFloor),
          max leaf.coordinateFloor (min left.coordinateFloor right.coordinateFloor),
          .split leaf left.cover right.cover⟩

end PreparedTraceClearance

open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Riemann.Branches in
set_option genInjectivity false in
/-- Factory equalities for the cached polynomial, source, initial leaf and cover of `PreparedTraceClearance`. -/
structure PreparedTraceClearanceLaws {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Basic.Canonical} (segment : ClearSegment polynomial ambient start finish)
    (composed : GaussianPolynomial)
    (source : Cover.Leaf.Source (Components.realPart composed) (Components.imagPart composed))
    (initial : Cover.Leaf source PreparedTraceClearance.traceParameters)
    (cover : Cover.Prepare.Prepared source PreparedTraceClearance.traceParameters) : Prop where
  /-- The cache equals the original segment polynomial construction. -/
  composed_eq : composed = ClearSheetContinuation.segmentPolynomial segment
  /-- The source equals the exact original preparation of those cached component polynomials. -/
  source_eq : source = Cover.Leaf.Source.prepare
    (Components.realPart composed) (Components.imagPart composed)
  /-- The leaf equals the exact original source preparation on the retained trace interval. -/
  initial_eq : initial = Cover.Leaf.prepare source PreparedTraceClearance.traceParameters
  /-- The cover equals the original initial leaf refined through the fixed depth-eight procedure. -/
  cover_eq : cover = PreparedTraceClearance.refineTraceClearance initial 8

open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Riemann.Branches in
set_option genInjectivity false in
/-- Cached clearance data for the polynomial restricted to an original cleared segment.

Exact equations retain the composed polynomial, prepared real/imaginary source, initial unit-interval leaf and the
depth-eight refined cover; these remain the original executable constructions. -/
structure PreparedTraceClearance {polynomial : GaussianPolynomial} {ambient : Box}
    {start finish : Basic.Canonical} (segment : ClearSegment polynomial ambient start finish) where
  /-- The cached original polynomial composed with the exact retained segment parameterization. -/ composed :
    GaussianPolynomial
  /-- The retained clearance source for the exact cached real and imaginary polynomials. -/ source :
    Cover.Leaf.Source
    (Components.realPart composed) (Components.imagPart composed)
  /-- The retained original clearance leaf on the exact unit trace interval. -/ initial :
    Cover.Leaf
    source _root_.Purelib.Riemann.Paths.PreparedTraceClearance.traceParameters
  /-- The cached refined clearance cover for the exact original source and trace interval. -/ cover :
    Cover.Prepare.Prepared source _root_.Purelib.Riemann.Paths.PreparedTraceClearance.traceParameters
  /-- The factory equalities identifying the cached polynomial, source, leaf and cover. -/
  laws : PreparedTraceClearanceLaws segment composed source initial cover

constructive_injectivity PreparedTraceClearance

namespace PreparedTraceClearance

variable {polynomial : GaussianPolynomial} {ambient :
  Box} {start finish : Data.Gaussian.Basic.Canonical}
  {segment : ClearSegment polynomial ambient start finish}

open Purelib.Riemann.Branches in
/-- The cache equals the original segment polynomial construction. -/
theorem composed_eq (clearance : PreparedTraceClearance segment) :
    clearance.composed = ClearSheetContinuation.segmentPolynomial segment :=
  clearance.laws.composed_eq

open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
/-- The source equals the exact original preparation of those cached component polynomials. -/
theorem source_eq (clearance : PreparedTraceClearance segment) :
    clearance.source = Cover.Leaf.Source.prepare
      (Components.realPart clearance.composed) (Components.imagPart clearance.composed) :=
  clearance.laws.source_eq

open Purelib.Polynomial in
/-- The leaf equals the exact original source preparation on the retained trace interval. -/
theorem initial_eq (clearance : PreparedTraceClearance segment) :
    clearance.initial = Cover.Leaf.prepare clearance.source traceParameters :=
  clearance.laws.initial_eq

/-- The cover equals the original initial leaf refined through the fixed depth-eight procedure. -/
theorem cover_eq (clearance : PreparedTraceClearance segment) :
    clearance.cover = refineTraceClearance clearance.initial 8 :=
  clearance.laws.cover_eq

open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Riemann.Branches in
/-- Cache the exact segment polynomial, component source, initial leaf and depth-eight refined clearance cover. -/
def build (segment : ClearSegment polynomial ambient start finish) : PreparedTraceClearance segment
  :=
  let composed := ClearSheetContinuation.segmentPolynomial segment
  let source := Cover.Leaf.Source.prepare
    (Components.realPart composed) (Components.imagPart composed)
  let initial := Cover.Leaf.prepare source traceParameters
  { composed
    source
    initial
    cover := refineTraceClearance initial 8
    laws := ⟨rfl, rfl, rfl, rfl⟩ }

open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Riemann.Branches in
/-- The retained cover's coordinate floor bounds the maximum absolute coordinate of the original polynomial along the
segment.

The exact composed-polynomial equation identifies each retained unit-interval evaluation with the original segment
point, preserving the cached cover witness. -/
theorem coordinate_le (clearance : PreparedTraceClearance segment) (parameter : Rational)
    (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
    clearance.cover.coordinateFloor ≤
      max (Fraction.abs (polynomial.eval (segment.pointAt parameter)).re)
        (Fraction.abs (polynomial.eval (segment.pointAt parameter)).im) := by
  have bound := clearance.cover.cover.coordinate_le (parameter := parameter) inside
  have evaluated : clearance.composed.eval (Cast.Path.ofCoordinate parameter) =
      polynomial.eval (segment.pointAt parameter) :=
    (congrArg (fun p : GaussianPolynomial => p.eval (Cast.Path.ofCoordinate parameter))
      clearance.composed_eq).trans
        (ClearSheetContinuation.segmentPolynomial_eval segment parameter)
  rw [Components.eval_realPart, Components.eval_imagPart, evaluated] at bound
  exact bound

end PreparedTraceClearance

end Purelib.Riemann.Paths
