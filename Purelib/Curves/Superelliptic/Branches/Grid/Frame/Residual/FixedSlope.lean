module

public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual.CapPayments
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope
public import Purelib.Data.Vector.Dependent

/-! # Framing the original branch grid at physical caps inside the fixed-slope supports -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}

set_option genInjectivity false in
/-- The original neighborhood cap, its fixed model support and one chosen half-width physical cap.

The actual source is stored outside the physical and model operations. The
two refinements retain its original center and coefficient, while the
physical radius pays the gap needed for the named corner samples.
-/
public structure FixedSlopeCap (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree)
    (index : Fin curve.polynomial.natDegree) : Type 2 where
  /-- The retained source cap with its radius bound against the neighborhood cap. -/
  sourceData : {cap : Cap neighborhoods index // cap.radius ≤ neighborhoods.capRadius index}
  /-- The retained fixed-slope model support on the cached source cap. -/
  supportData : sourceData.val.FixedSlopeSupport higher
  /-- The retained target radius of the physical cap refinement. -/
  radius : Fraction.Rational
  /-- The retained physical cap refinement paying the half-width gap. -/
  physicalData : {physical : supportData.cap.Refinement radius // physical.val.radius * 2 ≤ supportData.cap.radius}

namespace FixedSlopeCap

variable {index : Fin curve.polynomial.natDegree}

/-- Choose the fixed model support first, then use the original spatial chooser for its physical cap. -/
public def prepare (source : {cap : Cap neighborhoods index // cap.radius ≤ neighborhoods.capRadius index})
    (higher : 1 < curve.polynomial.natDegree) : FixedSlopeCap neighborhoods higher index :=
  let support := source.val.prepareFixedSlopeSupport higher
  let spatial := support.cap.refineForSpatialBound support.cap.radius support.cap.radius_positive
  ⟨source, support, spatial.1, ⟨spatial.2.val,
    support.cap.refineForSpatialBound_twice_radius_le support.cap.radius support.cap.radius_positive⟩⟩

/-- Read the exact source cap already retained by this branch entry. -/
@[expose] public def source (entry : FixedSlopeCap neighborhoods higher index) : Cap neighborhoods index :=
  entry.sourceData.val

/-- Read the fixed support on the same cached original source cap. -/
@[expose] public def support (entry : FixedSlopeCap neighborhoods higher index) :
    entry.source.FixedSlopeSupport higher := entry.supportData

/-- The physical cap is the original stored refinement of the actual fixed model support. -/
@[expose] public def physical (entry : FixedSlopeCap neighborhoods higher index) : Cap neighborhoods index :=
  entry.physicalData.val.val

/-- Its same radius pays the support's full physical half-width gap. -/
public theorem physical_radius_bound (entry : FixedSlopeCap neighborhoods higher index) :
    entry.physical.radius * 2 ≤ entry.support.cap.radius :=
  entry.physicalData.property

/-- Each chosen physical cap is narrow enough for the original framed-grid selection. -/
public theorem physical_framing_bound (entry : FixedSlopeCap neighborhoods higher index) :
    entry.physical.radius ≤ neighborhoods.capRadius index :=
  (entry.physicalData.val.property.2.2.2.right.le.trans
    entry.support.spatial.2.val.property.2.2.2.right.le).trans entry.sourceData.property

end FixedSlopeCap

/-- The original selected physical cap bank with the radius certificates needed by framing. -/
public def fixedSlopeFramingCaps (entries : DependentVector fun index => FixedSlopeCap neighborhoods higher index) :
    DependentVector fun index => {cap : Cap neighborhoods index // cap.radius ≤ neighborhoods.capRadius index} :=
  DependentVector.ofFn fun index => ⟨(entries.get index).physical, (entries.get index).physical_framing_bound⟩

/-- Framing reads exactly the selected physical cap from the retained branch entry. -/
public theorem fixedSlopeFramingCaps_get
    (entries : DependentVector fun index => FixedSlopeCap neighborhoods higher index)
    (index : Fin curve.polynomial.natDegree) :
    ((fixedSlopeFramingCaps entries).get index).val = (entries.get index).physical := by
  let choose (index : Fin curve.polynomial.natDegree) :
      {cap : Cap neighborhoods index // cap.radius ≤ neighborhoods.capRadius index} :=
    ⟨(entries.get index).physical, (entries.get index).physical_framing_bound⟩
  change ((DependentVector.ofFn choose).get index).val = (choose index).val
  exact congrArg (fun held => held.val) (DependentVector.ofFn_get choose index)

/-- Fixed model supports paired with the original framed payments for their actual physical caps. -/
@[expose] public def FixedSlopeFrame (original : BranchGrid neighborhoods higher) : Type 3 :=
  (entries : DependentVector fun index => FixedSlopeCap neighborhoods higher index) ×
  (domains : ChartDomains original) ×
    DependentVector fun index =>
      {paid : domains.CapPayment index // paid.cap = ((fixedSlopeFramingCaps entries).get index).val}

/-- Select all original supports and physical caps once before the original grid framing. -/
public def prepareFixedSlopeFrame (original : BranchGrid neighborhoods higher) : FixedSlopeFrame original :=
  let entries := DependentVector.ofFn fun index =>
    let source := Cap.ofNeighborhoods neighborhoods index
    FixedSlopeCap.prepare ⟨source, show source.radius ≤ neighborhoods.capRadius index from
      Purelib.Data.Rat.Fraction.Order.Basic.le_refl _⟩ higher
  ⟨entries, ofSelectedCaps original (fixedSlopeFramingCaps entries)⟩

namespace FixedSlopeFrame

variable {original : BranchGrid neighborhoods higher}

/-- The framed domains are the actual result of framing at the saved physical caps. -/
@[expose] public def domains (frame : FixedSlopeFrame original) : ChartDomains original := frame.2.1

/-- The original branch entry retains its model support and physical cap. -/
@[expose] public def get (frame : FixedSlopeFrame original) (index : Fin curve.polynomial.natDegree) :
    FixedSlopeCap neighborhoods higher index := frame.1.get index

/-- Read the exact original cell payment without rebuilding its cap or allowance. -/
public def paidAt (frame : FixedSlopeFrame original) (index : Fin curve.polynomial.natDegree) :
    frame.domains.CapPayment index := (frame.2.2.get index).val

/-- The original paid cell uses the same physical cap chosen beneath the fixed support. -/
public theorem paidAt_cap (frame : FixedSlopeFrame original) (index : Fin curve.polynomial.natDegree) :
    (frame.paidAt index).cap = (frame.get index).physical :=
  (frame.2.2.get index).property.trans (fixedSlopeFramingCaps_get frame.1 index)

/-- The retained cell payment carries the physical half-width bound into the later collar constructor. -/
public theorem paidAt_radius_bound (frame : FixedSlopeFrame original) (index : Fin curve.polynomial.natDegree) :
    (frame.paidAt index).cap.radius * 2 ≤ (frame.get index).support.cap.radius :=
  (congrArg (fun cap : Cap neighborhoods index => cap.radius * 2) (frame.paidAt_cap index)).trans_le
    (frame.get index).physical_radius_bound

end FixedSlopeFrame

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed
