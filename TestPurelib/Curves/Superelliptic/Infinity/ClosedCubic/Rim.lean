module

import TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic.Rim.Bank
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Readback
import TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic.Fixture

/-! # Centered primitive readings on all original closed cubic disks -/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic

/-- Every original face of each installed cubic disk has the same centered primitive reading. -/
private theorem cubicDiskPrimitives_center (component : Fin perimeter.decomposition.components.length)
    (face : Fin (closed.1.get component).1.length) :
    let installed := (cubicDiskPrimitiveBank ()).val.get component
    installed.2.2.2.val face 0 = 0 :=
  let installed := (cubicDiskPrimitiveBank ()).val.get component
  (installed.face_readings face).1

end TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic
