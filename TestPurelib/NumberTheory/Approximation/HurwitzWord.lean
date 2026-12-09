module

import Purelib.NumberTheory.Approximation.Hurwitz.CCL.Preparation
import Purelib.Geometry.Projective.Chordal.Enclosure.Box
meta import Purelib.Data.GaussianInt.Fraction.Basic
meta import Purelib.NumberTheory.Approximation.Hurwitz.CCL.Preparation
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field

/-! # Common Hurwitz digits, terminal quotients and half-integer rounding boundaries -/

namespace TestPurelib.NumberTheory.Approximation.HurwitzWord

open Purelib.Data
open Purelib.Data.ComplexContinuedFraction.Hurwitz
open Purelib.NumberTheory.Approximation.Hurwitz.CCL

/-- The stable two-digit word of one third also starts the encoding at the selected box corner. -/
private def thirdWord : Bool :=
  match prepareWord 1 (GaussianInt.Fraction.ofGaussian ⟨1 / 3, 0⟩) with
  | .inl saved =>
    let corner := GaussianInt.Fraction.ofGaussian saved.region.box.anchor
    saved.digits == [⟨0, 0⟩, ⟨3, 0⟩] && (Encoding.encode corner).take 2 == saved.digits
  | .inr _ => false

#guard thirdWord

/-- A saved word also certifies a different reference reading inside its paid projective box. -/
private def thirdWordRead : Bool :=
  let f := GaussianInt.Fraction.ofGaussian ⟨1 / 3, 0⟩
  match prepareWord 1 f with
  | .inr _ => false
  | .inl saved =>
    let z : Gaussian.Basic.Canonical := ⟨(saved.region.box.xLower + f.value.re) / 2, f.value.im⟩
    let p := Purelib.Geometry.Projective.Line.Proj.affine z
    let valid := Purelib.Geometry.Projective.Line.Gaussian.Proj.affine_hasNonzeroCoordinate z
    let disk : Purelib.Geometry.Projective.Chordal.Enclosure (fun q => q = p) :=
      ⟨p, 0, valid, by decide, fun h => h ▸ valid, fun h => h ▸
        (Purelib.Geometry.Projective.Chordal.Basic.chordalSq_eq_zero_of_equivalent rfl).le⟩
    match saved.region.readEnclosure disk with
    | .ok _ => true
    | .error _ => false

#guard thirdWordRead

/-- Identify termination at the first successor in the retained quotient path. -/
private def nextTerminal {f : GaussianInt.Fraction} {more : Nat} : WordStop f more → Bool
  | .next _ (.terminal _) => true
  | _ => false

/-- The requested third digit fails at the terminal second quotient. -/
private def thirdStops : Bool :=
  match prepareWord 2 (GaussianInt.Fraction.ofGaussian ⟨1 / 3, 0⟩) with
  | .inr reason => nextTerminal reason
  | _ => false

#guard thirdStops

/-- A half-integer reference has no open two-sided neighbourhood with a single first digit. -/
private def halfBoundary : Bool :=
  match prepareWord 0 (GaussianInt.Fraction.ofGaussian ⟨1 / 2, 0⟩) with
  | .inr (.boundary _) => true
  | _ => false

#guard halfBoundary

end TestPurelib.NumberTheory.Approximation.HurwitzWord
