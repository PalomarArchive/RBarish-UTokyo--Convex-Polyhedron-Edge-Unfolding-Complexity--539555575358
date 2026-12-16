module
public import ConvexUnfolding.Nets.Tables.ReliefContactEntryShape
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefentrybounds27000 : (List.range' 27000 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds27150 : (List.range' 27150 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds27300 : (List.range' 27300 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds27450 : (List.range' 27450 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds27600 : (List.range' 27600 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds27750 : (List.range' 27750 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds27900 : (List.range' 27900 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds28050 : (List.range' 28050 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds28200 : (List.range' 28200 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds28350 : (List.range' 28350 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds28500 : (List.range' 28500 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds28650 : (List.range' 28650 150).all entryShape=true := by decide +kernel
theorem checkRegionReliefEntryBounds15 (a : Nat) (lo : 27000≤a) (hi : a<28800) : entryShape a=true := by
  by_cases s27900 : a<27900
  ·
    by_cases s27450 : a<27450
    ·
      by_cases s27150 : a<27150
      ·
        exact List.all_eq_true.mp reliefentrybounds27000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s27300 : a<27300
        ·
          exact List.all_eq_true.mp reliefentrybounds27150 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds27300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s27600 : a<27600
      ·
        exact List.all_eq_true.mp reliefentrybounds27450 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s27750 : a<27750
        ·
          exact List.all_eq_true.mp reliefentrybounds27600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds27750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s28350 : a<28350
    ·
      by_cases s28050 : a<28050
      ·
        exact List.all_eq_true.mp reliefentrybounds27900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28200 : a<28200
        ·
          exact List.all_eq_true.mp reliefentrybounds28050 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds28200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s28500 : a<28500
      ·
        exact List.all_eq_true.mp reliefentrybounds28350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28650 : a<28650
        ·
          exact List.all_eq_true.mp reliefentrybounds28500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds28650 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
