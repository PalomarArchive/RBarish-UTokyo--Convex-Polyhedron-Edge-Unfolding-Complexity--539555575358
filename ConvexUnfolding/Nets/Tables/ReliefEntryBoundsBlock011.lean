module
public import ConvexUnfolding.Nets.Tables.ReliefContactEntryShape
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefentrybounds19800 : (List.range' 19800 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds19950 : (List.range' 19950 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds20100 : (List.range' 20100 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds20250 : (List.range' 20250 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds20400 : (List.range' 20400 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds20550 : (List.range' 20550 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds20700 : (List.range' 20700 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds20850 : (List.range' 20850 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds21000 : (List.range' 21000 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds21150 : (List.range' 21150 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds21300 : (List.range' 21300 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds21450 : (List.range' 21450 150).all entryShape=true := by decide +kernel
theorem checkRegionReliefEntryBounds11 (a : Nat) (lo : 19800≤a) (hi : a<21600) : entryShape a=true := by
  by_cases s20700 : a<20700
  ·
    by_cases s20250 : a<20250
    ·
      by_cases s19950 : a<19950
      ·
        exact List.all_eq_true.mp reliefentrybounds19800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20100 : a<20100
        ·
          exact List.all_eq_true.mp reliefentrybounds19950 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds20100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s20400 : a<20400
      ·
        exact List.all_eq_true.mp reliefentrybounds20250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s20550 : a<20550
        ·
          exact List.all_eq_true.mp reliefentrybounds20400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds20550 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s21150 : a<21150
    ·
      by_cases s20850 : a<20850
      ·
        exact List.all_eq_true.mp reliefentrybounds20700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s21000 : a<21000
        ·
          exact List.all_eq_true.mp reliefentrybounds20850 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds21000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s21300 : a<21300
      ·
        exact List.all_eq_true.mp reliefentrybounds21150 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s21450 : a<21450
        ·
          exact List.all_eq_true.mp reliefentrybounds21300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds21450 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
