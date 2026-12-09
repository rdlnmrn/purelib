module
meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Curves.Legendre.Monodromy.Matrices
import Purelib.Topology.Knot.Braid.Word.Basic
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.LinearAlgebra.Matrix.Integral.Transpose
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Topology.Knot.Braid.Artin
import Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Dual
public import Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Homology
import Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Words

import Purelib.Topology.Surface.CellularHomology
public import Purelib.Curves.Legendre.Paths
import Purelib.Data.Fin.Bijection.Basic
import Purelib.RootIsolation.Progressive.Chamber.Frame
import Purelib.Topology.Knot.Braid.Basic
import Purelib.Topology.Surface.CellularHomology.GenusOne.Basic

open Purelib
open Purelib.Curves.Legendre
open Purelib.Curves.Legendre.Paths
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Matrix.Integral
open Purelib.Topology.Knot
open Purelib.Topology.Knot.Braid.ThreeStrand.Integral
open Purelib.Topology.Surface

public section

/-!
# Certified finite Legendre monodromy

Certified parameter loops are connected to the explicit genus-one homology
action through proof-valued Artin equivalence.  The loops around zero and one
are pure braids (squares of adjacent half-twists).  The infinity loop is the
reverse of their concatenation, so its matrix is derived from the certified
path laws rather than inserted independently.
-/

namespace Purelib.Curves.Legendre.Monodromy

open Purelib.Topology.Knot.Braid
open Purelib.LinearAlgebra

/-- A certified Legendre root chamber at the exact parameter. -/
abbrev Frame (parameter : Gaussian) :=
  Paths.Frame parameter
/-- A certified parameter path indexed by its original endpoint root frames. -/
abbrev Path {start finish : Gaussian}
    (left : Frame start) (right : Frame finish) :=
  Paths.Path left right
set_option genInjectivity false in
/-- Two certified loops based at the same Legendre chamber, together with finite Artin certificates identifying their
extracted words as the standard pure loops around zero and one. -/
structure StandardLoops {parameter : Gaussian}
    (frame : Frame parameter) where
  /-- The certified zero loop based at the retained original root chamber. -/ zeroPath : Path
    frame frame
  /-- The certified one loop based at the same original root chamber. -/ onePath : Path frame
    frame
  /-- The extracted zero-loop braid is Artin-equivalent to the standard pure zero braid. -/ zeroWord : Artin.Equivalent
    zeroPath.word zeroBraid
  /-- The extracted one-loop braid is Artin-equivalent to the standard pure one braid. -/ oneWord : Artin.Equivalent
    onePath.word oneBraid

constructive_injectivity StandardLoops

namespace StandardLoops

/-- Concatenate the retained zero loop followed by the retained one loop. -/
@[expose] def combinedPath {parameter : Gaussian}
    {frame : Frame parameter} (loops : StandardLoops frame) :
      Path frame frame :=
  loops.zeroPath.append loops.onePath

/-- The infinity loop is not extra remembered data: it is path reversal of the zero-then-one product under the locked
concatenation convention. -/
@[expose] def infinityPath {parameter : Gaussian}
    {frame : Frame parameter} (loops : StandardLoops frame) :
      Path frame frame :=
  loops.combinedPath.reverse

/-- Concatenate the combined zero-then-one path with its reversed infinity path. -/
@[expose] def productPath {parameter : Gaussian}
    {frame : Frame parameter} (loops : StandardLoops frame) :
      Path frame frame :=
  loops.combinedPath.append loops.infinityPath

/-- The retained certified zero path has the standard homology action. -/
theorem zeroPath_matrix {parameter : Gaussian}
    {frame : Frame parameter} (loops : StandardLoops frame) :
    Words.wordMatrix loops.zeroPath.word = zeroMatrix :=
  (Words.equivalent_matrix_eq loops.zeroWord).trans zeroBraid_matrix

/-- The retained certified one path has the standard homology action. -/
theorem onePath_matrix {parameter : Gaussian}
    {frame : Frame parameter} (loops : StandardLoops frame) :
    Words.wordMatrix loops.onePath.word = oneMatrix :=
  (Words.equivalent_matrix_eq loops.oneWord).trans oneBraid_matrix

/-- The retained certified zero path has the standard dual period action. -/
theorem zeroPath_periodMatrix
    {parameter : Gaussian}
    {frame : Frame parameter} (loops : StandardLoops frame) :
    Dual.periodMatrix loops.zeroPath.word = zeroPeriodMatrix :=
  (Dual.equivalent_periodMatrix_eq loops.zeroWord).trans zeroBraid_periodMatrix

/-- The retained certified one path has the standard dual period action. -/
theorem onePath_periodMatrix
    {parameter : Gaussian}
    {frame : Frame parameter} (loops : StandardLoops frame) :
    Dual.periodMatrix loops.onePath.word = onePeriodMatrix :=
  (Dual.equivalent_periodMatrix_eq loops.oneWord).trans oneBraid_periodMatrix

/-- The combined retained path acts by the ordered product of the one and zero homology matrices. -/
theorem combinedPath_matrix {parameter : Gaussian}
    {frame : Frame parameter} (loops : StandardLoops frame) :
    Words.wordMatrix loops.combinedPath.word = Multiplication.mul oneMatrix zeroMatrix := by
  rw [combinedPath, Path.word_append,
    Words.wordMatrix_append, loops.zeroPath_matrix, loops.onePath_matrix]

/-- Reversing a certified path gives a two-sided inverse homology matrix. -/
theorem reversePath_matrix_identities
    {start finish : Gaussian}
    {left : Frame start} {right : Frame finish} (path :
      Path left right) :
    Multiplication.mul (Words.wordMatrix path.reverse.word) (Words.wordMatrix path.word) = Multiplication.identity ∧
      Multiplication.mul (Words.wordMatrix path.word) (Words.wordMatrix path.reverse.word) = Multiplication.identity :=
        by
  rw [Path.word_reverse]
  exact Words.wordMatrix_inverse_identities path.word

/-- The infinity matrix follows from reversal and the already certified zero and one matrices. -/
theorem infinityPath_matrix
    {parameter : Gaussian}
    {frame : Frame parameter} (loops : StandardLoops frame) :
    Words.wordMatrix loops.infinityPath.word = infinityMatrix := by
  have reverseLeft := (reversePath_matrix_identities loops.combinedPath).1
  change Multiplication.mul (Words.wordMatrix loops.infinityPath.word)
      (Words.wordMatrix loops.combinedPath.word) = Multiplication.identity at reverseLeft
  have combined := loops.combinedPath_matrix
  calc
    Words.wordMatrix loops.infinityPath.word =
        Multiplication.mul (Words.wordMatrix loops.infinityPath.word) Multiplication.identity :=
      (Multiplication.mul_identity_int _).symm
    _ = Multiplication.mul (Words.wordMatrix loops.infinityPath.word)
          (Multiplication.mul (Words.wordMatrix loops.combinedPath.word) infinityMatrix) := by
      rw [combined, explicit_loop_product_right]
    _ = Multiplication.mul
          (Multiplication.mul (Words.wordMatrix loops.infinityPath.word)
            (Words.wordMatrix loops.combinedPath.word)) infinityMatrix :=
      (Multiplication.mul_assoc _ _ _).symm
    _ = Multiplication.mul Multiplication.identity infinityMatrix := by rw [reverseLeft]
    _ = infinityMatrix := Multiplication.identity_mul_int _

/-- The derived reversed infinity path has the standard dual period action. -/
theorem infinityPath_periodMatrix
    {parameter : Gaussian}
    {frame : Frame parameter} (loops : StandardLoops frame) :
    Dual.periodMatrix loops.infinityPath.word = infinityPeriodMatrix :=
      by
  unfold Dual.periodMatrix infinityPeriodMatrix
  rw [loops.infinityPath_matrix]

/-- The retained combined path followed by its reverse has identity homology action. -/
theorem productPath_matrix
    {parameter : Gaussian}
    {frame : Frame parameter} (loops : StandardLoops frame) :
    Words.wordMatrix loops.productPath.word = Multiplication.identity := by
  rw [productPath, Path.word_append,
    Words.wordMatrix_append, loops.infinityPath_matrix,
    loops.combinedPath_matrix, explicit_loop_product_left]

/-- The retained combined path followed by its reverse has identity dual period action. -/
theorem productPath_periodMatrix
    {parameter : Gaussian}
    {frame : Frame parameter} (loops : StandardLoops frame) :
    Dual.periodMatrix loops.productPath.word = Multiplication.identity
      := by
  unfold Dual.periodMatrix
  rw [loops.productPath_matrix, Transpose.transpose_identity]

/-- Any pure-braid path matching a label-fixing braid returns every original root owner to itself. -/
private theorem pure_root_transport {parameter : Gaussian} {frame : Frame parameter}
    (path : Path frame frame) {reference : Word 3}
    (sameWord : Artin.Equivalent path.word reference)
    (fixed : ∀ position : Fin 3, reference.permutation.forward position = position) (label : Fin 3) :
    path.ownerTransport.forward (frame.labels.forward label) = frame.labels.forward label := by
  let position := frame.projected.orderToOwner.backward (frame.labels.forward label)
  have ownerEq : frame.projected.ownerIndex position = frame.labels.forward label :=
    frame.projected.orderToOwner.forward_backward (frame.labels.forward label)
  have wordFixed : path.word.permutation.forward position = position :=
    (sameWord.permutationSame position).trans (fixed position)
  rw [← ownerEq]
  exact (path.ownerTransport_agrees position).trans (congrArg frame.projected.ownerIndex wordFixed)

/-- The certified zero loop returns every original root owner to itself. -/
theorem zero_root_transport {parameter : Gaussian} {frame : Frame parameter}
    (loops : StandardLoops frame) (label : Fin 3) :
    loops.zeroPath.ownerTransport.forward (frame.labels.forward label) = frame.labels.forward label :=
  pure_root_transport loops.zeroPath loops.zeroWord zeroBraid_permutation label

/-- The certified one loop returns every original root owner to itself. -/
theorem one_root_transport {parameter : Gaussian} {frame : Frame parameter}
    (loops : StandardLoops frame) (label : Fin 3) :
    loops.onePath.ownerTransport.forward (frame.labels.forward label) = frame.labels.forward label :=
  pure_root_transport loops.onePath loops.oneWord oneBraid_permutation label

set_option genInjectivity false in
/-- Root-owner transport guarantees for the zero and one loops of `Certificate`. -/
structure CertificateRoots {parameter : Gaussian}
    {frame : Frame parameter} (loops : StandardLoops frame) : Prop where
  /-- The retained zero loop fixes each original labelled root owner. -/
  zeroRoots : forall label,
    loops.zeroPath.ownerTransport.forward (frame.labels.forward label) = frame.labels.forward label
  /-- The retained one loop fixes each original labelled root owner. -/
  oneRoots : forall label,
    loops.onePath.ownerTransport.forward (frame.labels.forward label) = frame.labels.forward label

set_option genInjectivity false in
/-- Integral homology matrix guarantees for the standard loops and product path of `Certificate`. -/
structure CertificateHomology {parameter : Gaussian}
    {frame : Frame parameter} (loops : StandardLoops frame) : Prop where
  /-- The zero path realizes the displayed zero homology matrix. -/
  zeroAction : Words.wordMatrix loops.zeroPath.word = zeroMatrix
  /-- The one path realizes the displayed one homology matrix. -/
  oneAction : Words.wordMatrix loops.onePath.word = oneMatrix
  /-- The derived infinity path realizes the displayed infinity homology matrix. -/
  infinityAction : Words.wordMatrix loops.infinityPath.word = infinityMatrix
  /-- The concatenated loop product realizes the identity homology matrix. -/
  productAction : Words.wordMatrix loops.productPath.word = Multiplication.identity

set_option genInjectivity false in
/-- Dual period matrix guarantees for the standard loops and product path of `Certificate`. -/
structure CertificatePeriods {parameter : Gaussian}
    {frame : Frame parameter} (loops : StandardLoops frame) : Prop where
  /-- The zero path realizes the displayed zero dual period matrix. -/
  zeroPeriodAction : Dual.periodMatrix loops.zeroPath.word = zeroPeriodMatrix
  /-- The one path realizes the displayed one dual period matrix. -/
  onePeriodAction : Dual.periodMatrix loops.onePath.word = onePeriodMatrix
  /-- The derived infinity path realizes the displayed infinity dual period matrix. -/
  infinityPeriodAction : Dual.periodMatrix loops.infinityPath.word = infinityPeriodMatrix
  /-- The concatenated loop product realizes the identity dual period matrix. -/
  productPeriodAction : Dual.periodMatrix loops.productPath.word = Multiplication.identity

set_option genInjectivity false in
/-- Symplectic intersection-preservation guarantees for the standard loops of `Certificate`. -/
structure CertificateSymplectic {parameter : Gaussian}
    {frame : Frame parameter} (loops : StandardLoops frame) : Prop where
  /-- Transport around zero preserves the integral homology intersection pairing. -/
  zeroSymplectic : forall left right,
    CellularHomology.intersection
        (Homology.actWord loops.zeroPath.word left) (Homology.actWord loops.zeroPath.word right) =
      CellularHomology.intersection left right
  /-- Transport around one preserves the integral homology intersection pairing. -/
  oneSymplectic : forall left right,
    CellularHomology.intersection
        (Homology.actWord loops.onePath.word left) (Homology.actWord loops.onePath.word right) =
      CellularHomology.intersection left right
  /-- Transport around infinity preserves the integral homology intersection pairing. -/
  infinitySymplectic : forall left right,
    CellularHomology.intersection
        (Homology.actWord loops.infinityPath.word left)
        (Homology.actWord loops.infinityPath.word right) =
      CellularHomology.intersection left right

/-- The first finite headline package: root transport, integral symplectic Picard--Lefschetz matrices, reversal, and the
loop-product relation all come from the same certified paths. -/
structure Certificate {parameter : Gaussian}
    {frame : Frame parameter} (loops : StandardLoops frame) : Prop where
  /-- Root-owner transport guarantees for the zero and one loops. -/
  roots : CertificateRoots loops
  /-- Integral homology matrix guarantees for the standard loops and product path. -/
  homology : CertificateHomology loops
  /-- Dual period matrix guarantees for the standard loops and product path. -/
  periods : CertificatePeriods loops
  /-- Symplectic intersection-preservation guarantees for the standard loops. -/
  symplectic : CertificateSymplectic loops

namespace Certificate

/-- The retained zero loop fixes each original labelled root owner. -/
theorem zeroRoots {parameter : Gaussian} {frame : Frame parameter} {loops : StandardLoops frame}
    (certificate : Certificate loops) :
    forall label, loops.zeroPath.ownerTransport.forward (frame.labels.forward label) = frame.labels.forward label :=
  certificate.roots.zeroRoots

/-- The retained one loop fixes each original labelled root owner. -/
theorem oneRoots {parameter : Gaussian} {frame : Frame parameter} {loops : StandardLoops frame}
    (certificate : Certificate loops) :
    forall label, loops.onePath.ownerTransport.forward (frame.labels.forward label) = frame.labels.forward label :=
  certificate.roots.oneRoots

/-- The zero path realizes the displayed zero homology matrix. -/
theorem zeroAction {parameter : Gaussian} {frame : Frame parameter} {loops : StandardLoops frame}
    (certificate : Certificate loops) :
    Words.wordMatrix loops.zeroPath.word = zeroMatrix :=
  certificate.homology.zeroAction

/-- The one path realizes the displayed one homology matrix. -/
theorem oneAction {parameter : Gaussian} {frame : Frame parameter} {loops : StandardLoops frame}
    (certificate : Certificate loops) :
    Words.wordMatrix loops.onePath.word = oneMatrix :=
  certificate.homology.oneAction

/-- The derived infinity path realizes the displayed infinity homology matrix. -/
theorem infinityAction {parameter : Gaussian} {frame : Frame parameter} {loops : StandardLoops frame}
    (certificate : Certificate loops) :
    Words.wordMatrix loops.infinityPath.word = infinityMatrix :=
  certificate.homology.infinityAction

/-- The concatenated loop product realizes the identity homology matrix. -/
theorem productAction {parameter : Gaussian} {frame : Frame parameter} {loops : StandardLoops frame}
    (certificate : Certificate loops) :
    Words.wordMatrix loops.productPath.word = Multiplication.identity :=
  certificate.homology.productAction

/-- The zero path realizes the displayed zero dual period matrix. -/
theorem zeroPeriodAction {parameter : Gaussian} {frame : Frame parameter} {loops : StandardLoops frame}
    (certificate : Certificate loops) :
    Dual.periodMatrix loops.zeroPath.word = zeroPeriodMatrix :=
  certificate.periods.zeroPeriodAction

/-- The one path realizes the displayed one dual period matrix. -/
theorem onePeriodAction {parameter : Gaussian} {frame : Frame parameter} {loops : StandardLoops frame}
    (certificate : Certificate loops) :
    Dual.periodMatrix loops.onePath.word = onePeriodMatrix :=
  certificate.periods.onePeriodAction

/-- The derived infinity path realizes the displayed infinity dual period matrix. -/
theorem infinityPeriodAction {parameter : Gaussian} {frame : Frame parameter} {loops : StandardLoops frame}
    (certificate : Certificate loops) :
    Dual.periodMatrix loops.infinityPath.word = infinityPeriodMatrix :=
  certificate.periods.infinityPeriodAction

/-- The concatenated loop product realizes the identity dual period matrix. -/
theorem productPeriodAction {parameter : Gaussian} {frame : Frame parameter} {loops : StandardLoops frame}
    (certificate : Certificate loops) :
    Dual.periodMatrix loops.productPath.word = Multiplication.identity :=
  certificate.periods.productPeriodAction

/-- Transport around zero preserves the integral homology intersection pairing. -/
theorem zeroSymplectic {parameter : Gaussian} {frame : Frame parameter} {loops : StandardLoops frame}
    (certificate : Certificate loops) :
    forall left right,
      CellularHomology.intersection
          (Homology.actWord loops.zeroPath.word left) (Homology.actWord loops.zeroPath.word right) =
        CellularHomology.intersection left right :=
  certificate.symplectic.zeroSymplectic

/-- Transport around one preserves the integral homology intersection pairing. -/
theorem oneSymplectic {parameter : Gaussian} {frame : Frame parameter} {loops : StandardLoops frame}
    (certificate : Certificate loops) :
    forall left right,
      CellularHomology.intersection
          (Homology.actWord loops.onePath.word left) (Homology.actWord loops.onePath.word right) =
        CellularHomology.intersection left right :=
  certificate.symplectic.oneSymplectic

/-- Transport around infinity preserves the integral homology intersection pairing. -/
theorem infinitySymplectic {parameter : Gaussian} {frame : Frame parameter} {loops : StandardLoops frame}
    (certificate : Certificate loops) :
    forall left right,
      CellularHomology.intersection
          (Homology.actWord loops.infinityPath.word left)
          (Homology.actWord loops.infinityPath.word right) =
        CellularHomology.intersection left right :=
  certificate.symplectic.infinitySymplectic

end Certificate

/-- Assemble the root, homology, period and intersection guarantees of the same retained standard paths.

The infinity and product guarantees are derived from path reversal and concatenation, while the Artin witnesses identify
the zero and one actions. -/
theorem certificate {parameter : Gaussian}
    {frame : Frame parameter} (loops : StandardLoops frame) :
    Certificate loops where
  roots :=
    { zeroRoots := loops.zero_root_transport
      oneRoots := loops.one_root_transport }
  homology :=
    { zeroAction := loops.zeroPath_matrix
      oneAction := loops.onePath_matrix
      infinityAction := loops.infinityPath_matrix
      productAction := loops.productPath_matrix }
  periods :=
    { zeroPeriodAction := loops.zeroPath_periodMatrix
      onePeriodAction := loops.onePath_periodMatrix
      infinityPeriodAction := loops.infinityPath_periodMatrix
      productPeriodAction := loops.productPath_periodMatrix }
  symplectic :=
    { zeroSymplectic := Homology.word_preserves_intersection loops.zeroPath.word
      oneSymplectic := Homology.word_preserves_intersection loops.onePath.word
      infinitySymplectic := Homology.word_preserves_intersection loops.infinityPath.word }

end StandardLoops

end Purelib.Curves.Legendre.Monodromy

end
