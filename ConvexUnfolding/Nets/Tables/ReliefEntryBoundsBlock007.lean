module
public import ConvexUnfolding.Nets.Tables.ReliefContactEntryShape
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefentrybounds12600 : (List.range' 12600 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds12750 : (List.range' 12750 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds12900 : (List.range' 12900 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds13050 : (List.range' 13050 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds13200 : (List.range' 13200 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds13350 : (List.range' 13350 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds13500 : (List.range' 13500 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds13650 : (List.range' 13650 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds13800 : (List.range' 13800 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds13950 : (List.range' 13950 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds14100 : (List.range' 14100 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds14250 : (List.range' 14250 150).all entryShape=true := by decide +kernel
theorem checkRegionReliefEntryBounds7 (a : Nat) (lo : 12600≤a) (hi : a<14400) : entryShape a=true := by
  by_cases s13500 : a<13500
  ·
    by_cases s13050 : a<13050
    ·
      by_cases s12750 : a<12750
      ·
        exact List.all_eq_true.mp reliefentrybounds12600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s12900 : a<12900
        ·
          exact List.all_eq_true.mp reliefentrybounds12750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds12900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13200 : a<13200
      ·
        exact List.all_eq_true.mp reliefentrybounds13050 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13350 : a<13350
        ·
          exact List.all_eq_true.mp reliefentrybounds13200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds13350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s13950 : a<13950
    ·
      by_cases s13650 : a<13650
      ·
        exact List.all_eq_true.mp reliefentrybounds13500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13800 : a<13800
        ·
          exact List.all_eq_true.mp reliefentrybounds13650 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds13800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s14100 : a<14100
      ·
        exact List.all_eq_true.mp reliefentrybounds13950 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14250 : a<14250
        ·
          exact List.all_eq_true.mp reliefentrybounds14100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds14250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
