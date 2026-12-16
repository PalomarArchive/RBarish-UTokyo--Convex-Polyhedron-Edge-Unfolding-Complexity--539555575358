module
public import ConvexUnfolding.Nets.Tables.ReliefContactEntryShape
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefentrybounds14400 : (List.range' 14400 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds14550 : (List.range' 14550 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds14700 : (List.range' 14700 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds14850 : (List.range' 14850 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds15000 : (List.range' 15000 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds15150 : (List.range' 15150 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds15300 : (List.range' 15300 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds15450 : (List.range' 15450 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds15600 : (List.range' 15600 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds15750 : (List.range' 15750 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds15900 : (List.range' 15900 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds16050 : (List.range' 16050 150).all entryShape=true := by decide +kernel
theorem checkRegionReliefEntryBounds8 (a : Nat) (lo : 14400≤a) (hi : a<16200) : entryShape a=true := by
  by_cases s15300 : a<15300
  ·
    by_cases s14850 : a<14850
    ·
      by_cases s14550 : a<14550
      ·
        exact List.all_eq_true.mp reliefentrybounds14400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s14700 : a<14700
        ·
          exact List.all_eq_true.mp reliefentrybounds14550 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds14700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s15000 : a<15000
      ·
        exact List.all_eq_true.mp reliefentrybounds14850 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s15150 : a<15150
        ·
          exact List.all_eq_true.mp reliefentrybounds15000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds15150 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s15750 : a<15750
    ·
      by_cases s15450 : a<15450
      ·
        exact List.all_eq_true.mp reliefentrybounds15300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s15600 : a<15600
        ·
          exact List.all_eq_true.mp reliefentrybounds15450 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds15600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s15900 : a<15900
      ·
        exact List.all_eq_true.mp reliefentrybounds15750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s16050 : a<16050
        ·
          exact List.all_eq_true.mp reliefentrybounds15900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds16050 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
