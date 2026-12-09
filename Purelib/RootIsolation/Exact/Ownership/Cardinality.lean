module
import Purelib.RootIsolation.State.WindingOne.Transport
import Purelib.RootIsolation.Track.Newton.Build
import Purelib.Data.Fin.Cardinality
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
public import Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic
public import Purelib.Polynomial.Elimination.Axis.Certificate
public import Purelib.RootIsolation.Exact.Basic
import Purelib.RootIsolation.Exact.LargeSquare
import Purelib.RootIsolation.Exact.Ownership.Injective
import Purelib.RootIsolation.Exact.Ownership.Prepare
import Purelib.RootIsolation.Track.Basic

import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Polynomial.Dense.Basic
import Purelib.RootIsolation.State.WindingOne.Basic

open Purelib.Geometry.Rational

open Purelib.Polynomial

open Purelib.RootIsolation

section
@[expose] public section

/-!
# Choice-free degree-sharp maximality

The finite exact-isolation partition assigns every sufficiently refined
winding-one track to one displayed output cell.  Zero-winding remainder cells
cannot own such a track, and a raw-winding-four output cell cannot own two
separated tracks.  All searches below scan finite lists directly.
-/

namespace Purelib.RootIsolation.Exact.Ownership.Cardinality

/-- A supported pairwise-separated finite track family has size at most the original isolation output count.

The exact retained output-owner map is injective, so direct finite cardinality bounds apply to its original indices. -/
theorem family_card_le_output_count
    {p : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
    (degreeAtLeastTwo : 2 ≤ p.natDegree)
    (squarefree : Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate p)
    {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate p degreeBound)
    {count familyCount : Nat} (output : Exact.Basic.Output p ambient count)
    (family : Fin familyCount → Track.Basic.WindingOneTrack p ambient)
    (supported : ∀ index, (family index).initial.box.Refines output.support)
    (pairwise : ∀ left right, left ≠ right →
      (family left).initial.box.Separated (family right).initial.box) :
    familyCount ≤ count := open Purelib in by
  let owner : Fin familyCount → Fin output.tracks.length := fun index =>
    (Exact.Ownership.Prepare.selectOutputOwner degreeAtLeastTwo squarefree elimination output
      (family index) (supported index)).owner
  have ownerInjective : Function.Injective owner :=
    Exact.Ownership.Injective.selectedOwner_injective degreeAtLeastTwo squarefree elimination output
      family supported pairwise
  have cardinality :=
    Data.Fin.Cardinality.fin_card_le_of_injective_direct
      owner ownerInjective
  rw [output.tracks_length] at cardinality
  exact cardinality

/-- A separated family supported in an ambient enclosing the coefficient root square has size at most the degree.

The same original initial boxes extend into one finite symmetric support.
Degree-many isolation and original output-owner injectivity are used only
inside this proposition proof; no numerical root bank or track is replaced.
-/
theorem family_card_le_natDegree
    {p : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
    (degreeAtLeastTwo : 2 ≤ p.natDegree)
    (squarefree : Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate p)
    {degreeBound : Nat}
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate p degreeBound)
    (rootIncluded : (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox p).Refines ambient)
    {familyCount : Nat} (family : Fin familyCount → Track.Basic.WindingOneTrack p ambient)
    (pairwise : ∀ left right, left ≠ right →
      (family left).initial.box.Separated (family right).initial.box) :
    familyCount ≤ p.natDegree := by
  let radius := Dense.Gaussian.Bounds.RootRadius.Box.enclosingRadius p [ambient]
  have radiusGe := Dense.Gaussian.Bounds.RootRadius.Box.enclosingRadius_ge_coefficients p [ambient]
  let enclosing := Dense.Gaussian.Bounds.RootRadius.Box.enclosingSquare p [ambient]
  have included : ambient.Refines enclosing :=
    Dense.Gaussian.Bounds.RootRadius.Box.refines_enclosingSquare p List.mem_cons_self
  have degreePositive : 0 < p.natDegree := (by decide : (0 : Nat) < 2).trans_le degreeAtLeastTwo
  let bound := Clearance.Box.Dominance.Leading.exteriorClearanceBound p enclosing
  have boundPositive := Clearance.Box.Dominance.Leading.exteriorClearanceBound_positive degreePositive enclosing
  let states := fun index => State.WindingOne.Transport.enclose (family index).initial degreePositive
    enclosing rootIncluded included bound boundPositive rfl
  let extended := fun index => Track.Newton.Build.ofInitial degreeAtLeastTwo squarefree elimination (states index)
  have initialRead (index : Fin familyCount) : (extended index).initial.box = (family index).initial.box :=
    State.WindingOne.Transport.enclose_box (family index).initial degreePositive
      enclosing rootIncluded included bound boundPositive rfl
  let output := Exact.LargeSquare.isolateSymmetric degreeAtLeastTwo squarefree elimination (radius := radius) radiusGe
  apply family_card_le_output_count degreeAtLeastTwo squarefree elimination output extended
  · intro index
    rewrite [Exact.LargeSquare.isolateSymmetric_support degreeAtLeastTwo squarefree elimination radiusGe]
    exact (states index).refinesAmbient
  · intro first last different
    have firstRead := initialRead first
    have lastRead := initialRead last
    exact Eq.mpr (congrArg₂ (fun left right : Box => left.Separated right) firstRead lastRead)
      (pairwise first last different)

end Purelib.RootIsolation.Exact.Ownership.Cardinality

end
