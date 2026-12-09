module

public import Purelib.Geometry.Rational.Box.Polynomial.Integral
public import Purelib.Geometry.Rational.Box.Subdivision.Coordinate
import Purelib.Integration.CertifiedProgram.Comparison
import Purelib.Integration.Program.Gaussian.Cached.Basic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence

/-! # Operational comparison of original box integral programs across coordinate cuts -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Box (CoordinateCut)
open Purelib.Integration.CertifiedProgram.Program (output_equivalent_geometric add_output_equivalent_geometric)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Polynomial.Multivariate (Sparse)

section OutputComparison

variable {box : Box} {horizontal vertical : Nat → Sparse Rational 2}
    {family : Family (box := box) horizontal vertical} {source : Canonical → Rational}
    {scale : Rational} {parent : CachedProgram}

/-- Compare an original box integral output with the sum of its two original vertical restrictions.

The two child programs integrate the same source in original parent
coordinates. Their output states and approximation bounds come from the
supplied programs, with separate admissible residual scales.
-/
public def vertical_output_equivalent
    (integrates : Integrates family source scale parent)
    (cut : Rational) (inside : box.xLower ≤ cut ∧ cut ≤ box.xUpper)
    {leftHorizontal leftVertical rightHorizontal rightVertical : Nat → Sparse Rational 2}
    {leftFamily : Family (box := box.verticalLeft cut inside) leftHorizontal leftVertical}
    {rightFamily : Family (box := box.verticalRight cut inside) rightHorizontal rightVertical}
    {leftScale rightScale : Rational} {left right : CachedProgram}
    (first : Integrates leftFamily source leftScale left)
    (last : Integrates rightFamily source rightScale right) :
    NamedEquivalent parent.output.name (CoherentNamed.add left.output right.output).name :=
  (output_equivalent_geometric parent).trans
    ((integrates.vertical_geometric_equivalent cut inside first last parent.geometric left.geometric right.geometric
      (left.geometric.add right.geometric) parent.geometric_sample left.geometric_sample right.geometric_sample
      (fun _ => rfl)).trans (add_output_equivalent_geometric left right).symm)

/-- Compare an original box integral output with the sum of its two original horizontal restrictions.

Both child programs integrate the original source on the corresponding
closed coordinate restrictions, with their own sample and residual laws.
-/
public def horizontal_output_equivalent
    (integrates : Integrates family source scale parent)
    (cut : Rational) (inside : box.yLower ≤ cut ∧ cut ≤ box.yUpper)
    {lowerHorizontal lowerVertical upperHorizontal upperVertical : Nat → Sparse Rational 2}
    {lowerFamily : Family (box := box.horizontalLower cut inside) lowerHorizontal lowerVertical}
    {upperFamily : Family (box := box.horizontalUpper cut inside) upperHorizontal upperVertical}
    {lowerScale upperScale : Rational} {lower upper : CachedProgram}
    (first : Integrates lowerFamily source lowerScale lower)
    (last : Integrates upperFamily source upperScale upper) :
    NamedEquivalent parent.output.name (CoherentNamed.add lower.output upper.output).name :=
  (output_equivalent_geometric parent).trans
    ((integrates.horizontal_geometric_equivalent cut inside first last parent.geometric lower.geometric upper.geometric
      (lower.geometric.add upper.geometric) parent.geometric_sample lower.geometric_sample upper.geometric_sample
      (fun _ => rfl)).trans (add_output_equivalent_geometric lower upper).symm)

/-- Compare the original signed integral with the outputs of its two coordinate-cut children in order. -/
public def cut_output_equivalent
    (integrates : Integrates family source scale parent) (cut : CoordinateCut box)
    {leftHorizontal leftVertical rightHorizontal rightVertical : Nat → Sparse Rational 2}
    {leftFamily : Family (box := cut.child 0) leftHorizontal leftVertical}
    {rightFamily : Family (box := cut.child 1) rightHorizontal rightVertical}
    {leftScale rightScale : Rational} {left right : CachedProgram}
    (first : Integrates leftFamily source leftScale left)
    (last : Integrates rightFamily source rightScale right) :
    NamedEquivalent parent.output.name (CoherentNamed.add left.output right.output).name :=
  match cut with
  | .vertical coordinate inside => integrates.vertical_output_equivalent coordinate inside first last
  | .horizontal coordinate inside => integrates.horizontal_output_equivalent coordinate inside first last

end OutputComparison

set_option genInjectivity false in
/-- An integration certificate on a box together with its polynomial boundary family and residual scale. -/
public structure IntegralWitness (source : Canonical → Rational) (box : Box) (program : CachedProgram) where
  /-- Horizontal polynomial boundary sequence. -/
  horizontal : Nat → Sparse Rational 2
  /-- Vertical polynomial boundary sequence. -/
  vertical : Nat → Sparse Rational 2
  /-- Cached polynomial boundary family on the box. -/
  family : Family (box := box) horizontal vertical
  /-- Admissible residual scale. -/
  scale : Rational
  /-- Proof that the program integrates the source on this box. -/
  integrates : Integrates family source scale program

set_option genInjectivity false in
/-- A coordinate cut together with integration certificates for the parent and both ordered children. -/
public structure CutSplit (source : Canonical → Rational) (box : Box)
    (parent first last : CachedProgram) where
  /-- Coordinate cut splitting the parent box. -/
  cut : CoordinateCut box
  /-- Integration certificate on the parent box. -/
  parentMeaning : IntegralWitness source box parent
  /-- Integration certificate on the first child box. -/
  firstMeaning : IntegralWitness source (cut.child 0) first
  /-- Integration certificate on the second child box. -/
  lastMeaning : IntegralWitness source (cut.child 1) last

set_option genInjectivity false in
/-- An ordered tree of genuine box restrictions of the same integral source.

Each split retains the original parent and child programs and their
independent integration certificates. Child trees use the exact boxes and
program owners of the recorded coordinate cut.
-/
public inductive CutTree (source : Canonical → Rational) : Box → CachedProgram → Type where
  /-- Retain the original program as a terminal cell. -/
  | leaf {box : Box} (parent : CachedProgram) : CutTree source box parent
  /-- Split the actual parent and retain both child refinements in order. -/
  | split {box : Box} {parent first last : CachedProgram}
      (detail : CutSplit source box parent first last)
      (firstTree : CutTree source (detail.cut.child 0) first)
      (lastTree : CutTree source (detail.cut.child 1) last) : CutTree source box parent

/-- Compose the genuine cut comparisons and retain their ordered leaf output.

Each visited branch compares its own parent to its two retained child
programs. The returned sum reads the original terminal cell programs in
tree order and carries the equivalence to the root program.
-/
public def CutTree.compare {source : Canonical → Rational} {box : Box} {parent : CachedProgram}
    (tree : CutTree source box parent) :
    (refined : CoherentNamed) × NamedEquivalent parent.output.name refined.name :=
  match tree with
  | .leaf program => ⟨program.output, NamedEquivalent.refl _⟩
  | .split detail firstTree lastTree =>
    let first := firstTree.compare
    let last := lastTree.compare
    let refined := CoherentNamed.add first.1 last.1
    let compared := detail.parentMeaning.integrates.cut_output_equivalent detail.cut
      detail.firstMeaning.integrates detail.lastMeaning.integrates
    ⟨refined, compared.trans (coherentAdd_respects _ _ _ _ first.2 last.2)⟩

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates
