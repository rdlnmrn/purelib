module

public import Purelib.Geometry.Surfaces.Atlas
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Plane.Point.RationalMap

/-!
# Finite cell coverage in specified physical charts

The original cell word, cell-to-face assignment, parameter boxes and rational
maps remain indices of every preimage. A certified chart transports an already
computed native preimage to its specified physical region without selecting a
new cell or parameter. The image-containment law is separate from coverage;
neither operation asserts an integral or requires a region-map inverse Jacobian.
-/

public section

namespace Purelib.Geometry.Surfaces.Atlas

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)

universe u v

/-- A bounded preimage retains an original active cell in its original face.

Only the original cell and parameter are executable data. Word membership,
face ownership, the actual box and denominator domain, and the physical
image equation certify those same two values.
-/
abbrev CellPreimage {Ambient : Type u} {Cell : Type v} {faceCount : Nat}
    (position : Fin faceCount → Point Rational → Ambient) (cellFace : Cell → Fin faceCount)
    (boxes : Cell → Box) (maps : Cell → RationalMap) (word : List Cell)
    (face : Fin faceCount) (ambient : Ambient) :=
  (cell : Cell) × { parameter : Point Rational //
    cell ∈ word ∧ cellFace cell = face ∧ (boxes cell).Contains ⟨parameter.x, parameter.y⟩ ∧
      (maps cell).Defined parameter ∧ position face ((maps cell).eval parameter) = ambient }

/-- Coverage computes bounded preimages for every point of each specified physical region. -/
abbrev CellCoverage {Ambient : Type u} {Cell : Type v} {faceCount : Nat}
    (position : Fin faceCount → Point Rational → Ambient) (regions : Fin faceCount → Ambient → Prop)
    (cellFace : Cell → Fin faceCount) (boxes : Cell → Box) (maps : Cell → RationalMap) (word : List Cell) :=
  ∀ face ambient, regions face ambient → CellPreimage position cellFace boxes maps word face ambient

/-- Every active cell maps its entire closed box into its assigned specified region. -/
abbrev CellImages {Ambient : Type u} {Cell : Type v} {faceCount : Nat}
    (position : Fin faceCount → Point Rational → Ambient) (regions : Fin faceCount → Ambient → Prop)
    (cellFace : Cell → Fin faceCount) (boxes : Cell → Box) (maps : Cell → RationalMap) (word : List Cell) : Prop :=
  ∀ cell, cell ∈ word → ∀ parameter : Point Rational, (boxes cell).Contains ⟨parameter.x, parameter.y⟩ →
    (maps cell).Defined parameter ∧ regions (cellFace cell) (position (cellFace cell) ((maps cell).eval parameter))

namespace Chart

variable {Ambient : Type u} {Cell : Type v} {faceCount : Nat}
  {position : Fin faceCount → Point Rational → Ambient}
  {coordinates : Fin faceCount → Ambient → Point Rational}
  {domains : Fin faceCount → Point Rational → Prop} {regions : Fin faceCount → Ambient → Prop}
  {cellFace : Cell → Fin faceCount} {boxes : Cell → Box} {maps : Cell → RationalMap} {word : List Cell}

/-- Adopt a saved native preimage at the original inverse coordinate in the same physical chart.

The chart's original inverse equation changes only the image proof. The
supplied preimage's cell, parameter, word, assigned face, box and original
map-domain certificate are retained literally.
-/
def cellPreimage (charts : ∀ face, Chart (position face) (coordinates face) (domains face) (regions face))
    (face : Fin faceCount) (ambient : Ambient) (inside : regions face ambient)
    (saved : CellPreimage (fun _ point => point) cellFace boxes maps word face (coordinates face ambient)) :
    CellPreimage position cellFace boxes maps word face ambient :=
  ⟨saved.1, saved.2.val, saved.2.property.1, saved.2.property.2.1, saved.2.property.2.2.1,
    saved.2.property.2.2.2.1,
    (congrArg (position face) saved.2.property.2.2.2.2).trans
      ((charts face).position_coordinates ambient inside)⟩

/-- Physical adoption retains the exact original cell and parameter getters. -/
theorem cellPreimage_original
    (charts : ∀ face, Chart (position face) (coordinates face) (domains face) (regions face))
    (face : Fin faceCount) (ambient : Ambient) (inside : regions face ambient)
    (saved : CellPreimage (fun _ point => point) cellFace boxes maps word face (coordinates face ambient)) :
    (cellPreimage charts face ambient inside saved).1 = saved.1 ∧
      (cellPreimage charts face ambient inside saved).2.val = saved.2.val := ⟨rfl, rfl⟩

/-- Native finite coverage covers each independently specified physical chart region.

The native producer is applied once to the actual inverse coordinate. Its
existing branch and bounded preimage are then adopted; no new region map,
chart, inverse or parameter query is constructed.
-/
def cellCoverage (charts : ∀ face, Chart (position face) (coordinates face) (domains face) (regions face))
    (native : CellCoverage (fun _ point => point) domains cellFace boxes maps word) :
    CellCoverage position regions cellFace boxes maps word :=
  fun face ambient inside => cellPreimage charts face ambient inside
    (native face (coordinates face ambient) ((charts face).coordinates_mem ambient inside))

/-- The complete physical coverage factory is the same native query followed by proof-only adoption. -/
theorem cellCoverage_factory
    (charts : ∀ face, Chart (position face) (coordinates face) (domains face) (regions face))
    (native : CellCoverage (fun _ point => point) domains cellFace boxes maps word) :
    cellCoverage charts native = fun face ambient inside => cellPreimage charts face ambient inside
      (native face (coordinates face ambient) ((charts face).coordinates_mem ambient inside)) := by rfl

/-- The same charts transport whole closed-cell containment to the specified physical regions. -/
theorem cellImages (charts : ∀ face, Chart (position face) (coordinates face) (domains face) (regions face))
    (native : CellImages (fun _ point => point) domains cellFace boxes maps word) :
    CellImages position regions cellFace boxes maps word := by
  intro cell member parameter inside
  have original := native cell member parameter inside
  exact ⟨original.1, (charts (cellFace cell)).image_mem _ original.2⟩

end Chart

end Purelib.Geometry.Surfaces.Atlas
