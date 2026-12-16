module
public import ConvexUnfolding.Nets.Tables.ReliefContactEntryShape
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefentrybounds30600 : (List.range' 30600 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds30750 : (List.range' 30750 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds30900 : (List.range' 30900 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds31050 : (List.range' 31050 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds31200 : (List.range' 31200 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds31350 : (List.range' 31350 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds31500 : (List.range' 31500 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds31650 : (List.range' 31650 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds31800 : (List.range' 31800 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds31950 : (List.range' 31950 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds32100 : (List.range' 32100 74).all entryShape=true := by decide +kernel
theorem checkRegionReliefEntryBounds17 (a : Nat) (lo : 30600≤a) (hi : a<32174) : entryShape a=true := by
  by_cases s31350 : a<31350
  ·
    by_cases s30900 : a<30900
    ·
      by_cases s30750 : a<30750
      ·
        exact List.all_eq_true.mp reliefentrybounds30600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp reliefentrybounds30750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31050 : a<31050
      ·
        exact List.all_eq_true.mp reliefentrybounds30900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31200 : a<31200
        ·
          exact List.all_eq_true.mp reliefentrybounds31050 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds31200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s31800 : a<31800
    ·
      by_cases s31500 : a<31500
      ·
        exact List.all_eq_true.mp reliefentrybounds31350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31650 : a<31650
        ·
          exact List.all_eq_true.mp reliefentrybounds31500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds31650 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31950 : a<31950
      ·
        exact List.all_eq_true.mp reliefentrybounds31800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32100 : a<32100
        ·
          exact List.all_eq_true.mp reliefentrybounds31950 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds32100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
