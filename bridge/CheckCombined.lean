import PlanarField
import TracePull
import PlanarUnique
import SolvedFamily
import FlatIdentify
import ShapeCut
import SiteCopy
import WarpIdentify
import AllDimensions
import SmallDevice
import ChartCollars
import FlatState
import CurveField
import LogCollar
import CurveSmooth

/-! Release test. This file must fail while the unconditional theorem is absent. -/
example : Rotating.answer := Rotating.all_dimensions
#print axioms Rotating.all_dimensions
