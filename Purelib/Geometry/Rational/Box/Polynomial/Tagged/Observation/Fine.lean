module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation
import Purelib.Data.List.Membership

/-! # Squared-diagonal allowances on original tagged mesh samples -/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.Membership (mem_append mem_singleton)

/-- Every exact saved leaf retains the original mesh's squared-diagonal allowance. -/
theorem samples_diagonalSq_le {box : Box} {source : Canonical → Rational} {tolerance : Rational}
    (mesh : Mesh box) (fine : mesh.Fine tolerance)
    (sample : Sample source) (member : sample ∈ mesh.samples source) :
    sample.box.diagonalSq ≤ tolerance := by
  induction mesh with
  | leaf tag =>
      cases mem_singleton.mp member
      exact fine
  | vertical cut inside first last firstIH lastIH =>
      change sample ∈ first.samples source ++ last.samples source at member
      rcases mem_append.mp member with member | member
      · exact firstIH fine.1 member
      · exact lastIH fine.2 member
  | horizontal cut inside first last firstIH lastIH =>
      change sample ∈ first.samples source ++ last.samples source at member
      rcases mem_append.mp member with member | member
      · exact firstIH fine.1 member
      · exact lastIH fine.2 member

/-- Every retained observation sample has its original mesh's squared-diagonal allowance.

Membership reads the exact cached sample list. The observation's original
sample-list equation carries the same leaf and tag back to the original mesh.
-/
theorem Observation.sample_diagonalSq_le {box : Box} {mesh : Mesh box} {source : Canonical → Rational}
    {tolerance : Rational} (observed : Observation mesh source) (fine : mesh.Fine tolerance)
    (sample : Sample source) (member : sample ∈ observed.samples) :
    sample.box.diagonalSq ≤ tolerance :=
  samples_diagonalSq_le mesh fine sample (Eq.mp (congrArg (fun samples => sample ∈ samples) observed.samples_eq) member)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
