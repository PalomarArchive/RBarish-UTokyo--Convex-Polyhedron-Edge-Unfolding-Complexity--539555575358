module
public import ConvexUnfolding.Nets.Tables.ReliefContactEntryShape
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefentrybounds18000 : (List.range' 18000 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds18150 : (List.range' 18150 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds18300 : (List.range' 18300 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds18450 : (List.range' 18450 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds18600 : (List.range' 18600 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds18750 : (List.range' 18750 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds18900 : (List.range' 18900 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds19050 : (List.range' 19050 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds19200 : (List.range' 19200 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds19350 : (List.range' 19350 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds19500 : (List.range' 19500 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds19650 : (List.range' 19650 150).all entryShape=true := by decide +kernel
theorem checkRegionReliefEntryBounds10 (a : Nat) (lo : 18000≤a) (hi : a<19800) : entryShape a=true := by
  by_cases s18900 : a<18900
  ·
    by_cases s18450 : a<18450
    ·
      by_cases s18150 : a<18150
      ·
        exact List.all_eq_true.mp reliefentrybounds18000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18300 : a<18300
        ·
          exact List.all_eq_true.mp reliefentrybounds18150 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds18300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s18600 : a<18600
      ·
        exact List.all_eq_true.mp reliefentrybounds18450 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s18750 : a<18750
        ·
          exact List.all_eq_true.mp reliefentrybounds18600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds18750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s19350 : a<19350
    ·
      by_cases s19050 : a<19050
      ·
        exact List.all_eq_true.mp reliefentrybounds18900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19200 : a<19200
        ·
          exact List.all_eq_true.mp reliefentrybounds19050 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds19200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s19500 : a<19500
      ·
        exact List.all_eq_true.mp reliefentrybounds19350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s19650 : a<19650
        ·
          exact List.all_eq_true.mp reliefentrybounds19500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds19650 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
