module
public import ConvexUnfolding.Nets.Tables.ReliefContactEntryShape
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefentrybounds23400 : (List.range' 23400 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds23550 : (List.range' 23550 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds23700 : (List.range' 23700 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds23850 : (List.range' 23850 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds24000 : (List.range' 24000 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds24150 : (List.range' 24150 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds24300 : (List.range' 24300 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds24450 : (List.range' 24450 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds24600 : (List.range' 24600 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds24750 : (List.range' 24750 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds24900 : (List.range' 24900 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds25050 : (List.range' 25050 150).all entryShape=true := by decide +kernel
theorem checkRegionReliefEntryBounds13 (a : Nat) (lo : 23400≤a) (hi : a<25200) : entryShape a=true := by
  by_cases s24300 : a<24300
  ·
    by_cases s23850 : a<23850
    ·
      by_cases s23550 : a<23550
      ·
        exact List.all_eq_true.mp reliefentrybounds23400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23700 : a<23700
        ·
          exact List.all_eq_true.mp reliefentrybounds23550 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds23700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s24000 : a<24000
      ·
        exact List.all_eq_true.mp reliefentrybounds23850 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24150 : a<24150
        ·
          exact List.all_eq_true.mp reliefentrybounds24000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds24150 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s24750 : a<24750
    ·
      by_cases s24450 : a<24450
      ·
        exact List.all_eq_true.mp reliefentrybounds24300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24600 : a<24600
        ·
          exact List.all_eq_true.mp reliefentrybounds24450 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds24600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s24900 : a<24900
      ·
        exact List.all_eq_true.mp reliefentrybounds24750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25050 : a<25050
        ·
          exact List.all_eq_true.mp reliefentrybounds24900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds25050 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
