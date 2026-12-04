module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.GridOverlap
import Purelib.Data.List.Pairwise

/-! # Interior separation of original tagged mesh leaves -/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List

/-- The ordered samples of a cut tree have pairwise interior-separated boxes.

At each original cut, samples in opposite children refine the two boxes meeting
at the cut. The relation permits shared edges and repeated collapsed boxes. -/
theorem samples_interiorSeparated {box : Box} (mesh : Mesh box) (source : Canonical → Rational) :
    (mesh.samples source).Pairwise (fun first second => first.box.InteriorSeparated second.box) := by
  induction mesh with
  | leaf tag =>
      exact Pairwise.pairwise_singleton _ _
  | @vertical parent cut inside left right leftIH rightIH =>
      change (left.samples source ++ right.samples source).Pairwise _
      apply Pairwise.pairwise_append leftIH rightIH
      intro first firstMember second secondMember
      have children : (parent.verticalLeft cut inside).InteriorSeparated
          (parent.verticalRight cut inside) := Or.inl (le_refl cut)
      exact children.of_refines (GridOverlap.samples_refines left source first firstMember)
        (GridOverlap.samples_refines right source second secondMember)
  | @horizontal parent cut inside lower upper lowerIH upperIH =>
      change (lower.samples source ++ upper.samples source).Pairwise _
      apply Pairwise.pairwise_append lowerIH upperIH
      intro first firstMember second secondMember
      have children : (parent.horizontalLower cut inside).InteriorSeparated
          (parent.horizontalUpper cut inside) := Or.inr (Or.inr (Or.inl (le_refl cut)))
      exact children.of_refines (GridOverlap.samples_refines lower source first firstMember)
        (GridOverlap.samples_refines upper source second secondMember)

/-- Distinct indices in an existing observation select interior-separated leaf boxes.

The original observation's exact sample readback transports the cut-tree
certificate; the two finite indices identify occurrences even when boxes repeat. -/
theorem Observation.samples_interiorSeparated {box : Box} {mesh : Mesh box}
    {source : Canonical → Rational} (observation : Observation mesh source)
    (first second : Fin observation.samples.length) (different : first ≠ second) :
    (observation.samples.get first).box.InteriorSeparated (observation.samples.get second).box := by
  have pairwise : observation.samples.Pairwise
      (fun first second => first.box.InteriorSeparated second.box) := by
    rw [observation.samples_eq]
    exact Mesh.samples_interiorSeparated mesh source
  by_cases ordered : first.val < second.val
  · exact Pairwise.pairwise_get_of_val_lt pairwise first second ordered
  · have unequal : first.val ≠ second.val := fun equal => different (Fin.ext equal)
    have reversed : second.val < first.val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_gt ordered) unequal.symm
    exact Box.interiorSeparated_symm (Pairwise.pairwise_get_of_val_lt pairwise second first reversed)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

end
