module
public import Purelib.RootIsolation.Progressive.Closure.Basic
import Purelib.Approximation.Gaussian.Name.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent.State.Exact
public import Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table
import Purelib.RootIsolation.Progressive.Chamber.Target
public import Purelib.RootIsolation.Owner.Family.Transport
import Purelib.RootIsolation.Track.Transport
import Purelib.Data.List.Map
public import Purelib.RootIsolation.Progressive.Chamber.Frame

open Purelib.Approximation.Gaussian

open Purelib.RootIsolation

section
@[expose] public section

/-!
# Finite monodromy of persistent root owners

This file turns the local owner identity supplied by progressive polynomial
root continuation into a pathwise construction.  A path is an inductive
finite chain of certified chamber overlaps.  Each overlap carries rational
boxes on which the two displayed polynomials are connected by an explicit
finite Rouché certificate, together with the two-sided owner matching proved
by those boxes.  Folding the matchings returns a finite bijection; for a
closed chain this is the monodromy permutation.

There is no completed coefficient path, root, loop, or root space here.  All
objects are finite coefficient tables, rational boxes, finite winding
certificates, and functions between displayed finite index types.
-/

namespace Purelib.RootIsolation.Progressive.Chamber.Frame
namespace ChamberFrame

open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)
open Purelib.Approximation.Gaussian.Name.Coherent.State.Exact (exactCoefficientState exactCoefficientState_allowance)
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)

/-- Attach zero-allowance states to the exact reference coefficients when a progressive name is requested. -/
def progressiveReference (frame : ChamberFrame) : CoefficientTable :=
  ⟨frame.reference.values.map exactCoefficientState⟩

/-- Reading the progressive reference recovers the original exact polynomial. -/
theorem progressiveReference_polynomial (frame : ChamberFrame) :
    frame.progressiveReference.polynomial = frame.polynomial := by
  apply Purelib.Polynomial.Dense.Basic.DensePolynomial.ext
  change 1 :: (frame.reference.values.map exactCoefficientState).map
    Name.Coherent.State.CoefficientState.value = 1 :: frame.reference.values
  apply congrArg (1 :: ·)
  induction frame.reference.values with
  | nil => exact Eq.refl _
  | cons coefficient rest previous => exact congrArg (coefficient :: ·) previous

/-- The optional coefficient states retain the original finite index count. -/
theorem progressiveReference_degree (frame : ChamberFrame) :
    frame.progressiveReference.degree = frame.degree :=
  Purelib.Data.List.Map.length_map exactCoefficientState _

/-- Read an original exact frame index in the corresponding progressive chamber. -/
def progressiveIndex (frame : ChamberFrame) (index : frame.Index) : Fin frame.progressiveReference.degree :=
  Fin.cast frame.progressiveReference_degree.symm index

/-- Reuse the original owner boxes and maximality in the zero-allowance realization. -/
def progressiveChamber (frame : ChamberFrame) :
    Progressive.Chamber.Basic.SimpleRootChamber frame.progressiveReference :=
  let reference := frame.progressiveReference
  let same := frame.progressiveReference_polynomial
  let count := frame.progressiveReference_degree
  let squarefree : Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate
      reference.polynomial :=
    same.symm ▸ frame.chamber.squarefree
  let owners := Owner.Family.Transport.castOwnerFamilyFull same.symm count.symm frame.chamber.owners
  { degreeAtLeastTwo := count.symm ▸ frame.chamber.degreeAtLeastTwo
    squarefree := squarefree
    owners := owners
    referenceSmall := by
      let target := Progressive.Chamber.Target.simpleRootChamberTarget reference squarefree owners
      have positive := Progressive.Chamber.Target.simpleRootChamberTarget_pos reference squarefree owners
      change CoefficientTable.AllowancesLt (frame.reference.values.map exactCoefficientState) target
      generalize frame.reference.values = values
      induction values with
      | nil => trivial
      | cons coefficient rest previous =>
        simp only [List.map_cons, CoefficientTable.AllowancesLt, exactCoefficientState_allowance]
        exact ⟨positive, previous⟩
    referenceMaximality := by
      intro familyCount family separated
      let original := fun index =>
        Track.Transport.castWindingOneTrack same (congrArg largeSquareBox same) (family index)
      apply (frame.chamber.referenceMaximality original ?_).trans_eq count.symm
      intro first last different
      simpa only [original, Track.Transport.castWindingOneTrack_initial_box] using separated first last different }

/-- The executable degree-many persistent root family belonging to this
chamber frame. -/
def closure (frame :
  Progressive.Chamber.Frame.ChamberFrame) :
    Progressive.Closure.Basic.EffectiveAlgebraicClosure frame.progressiveChamber :=
  frame.progressiveChamber.effectiveAlgebraicClosure

/-- Read the productive arithmetic root name at the original finite chamber index. -/
def rootName (frame :
  Progressive.Chamber.Frame.ChamberFrame) (index : frame.Index) :
    Name.Basic.Named :=
  frame.closure.roots (frame.progressiveIndex index)
end ChamberFrame

end Purelib.RootIsolation.Progressive.Chamber.Frame

end
