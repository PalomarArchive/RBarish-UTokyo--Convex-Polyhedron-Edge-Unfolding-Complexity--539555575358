module

public import ConvexUnfolding.Nets.Tables.ReliefLookupCoef
public import ConvexUnfolding.Nets.Tables.ReliefCoarsePotentialData

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The literal trees of `ReliefLookupCoef` agree with their tables

Generated. A tree of an array literal is compared with `FastTable.ofList` of
its list in one kernel evaluation. A tree of the values of a function is compared value by value,
in pieces of 64, and `FastTable.tab_eq` turns the check into an equality of functions.
-/

@[expose] public section

namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
open ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionK.ExteriorAtlas


set_option maxRecDepth 1000000 in
theorem coefT_eq : coefT = FastTable.ofList coefficients.toList := by decide +kernel

end ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
